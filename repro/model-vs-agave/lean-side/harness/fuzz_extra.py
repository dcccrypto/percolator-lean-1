"""
Extended differential fuzzing generators:
  - Pure-Python exact Solana PDA derivation (off-curve Ed25519 check)
  - OracleAdapter Op 1 Crank CPI (Custom, PythV2, Chainlink, Switchboard, 2-leg ratio, EWMA, Hybrid AH)
  - EwmaOracle Op 0 Init, Op 1 Crank CPI, Op 2 TriggerSettle
  - InsuranceModule Op 0 InitPool, Op 3 CloseReceipt, Op 4 RequestWithdraw, Op 5 CancelWithdraw
  - Core stateful multi-step traces & edge cases
"""
import hashlib
import random
import struct
from typing import List, Tuple
import diff_fuzz as df

# Ed25519 prime field check for Solana off-curve PDA derivation
_ED_P = (1 << 255) - 19
_ED_D = (-121665 * pow(121666, _ED_P - 2, _ED_P)) % _ED_P

def is_on_ed25519_curve(b: bytes) -> bool:
    if len(b) != 32:
        return False
    y = int.from_bytes(b, "little") & ((1 << 255) - 1)
    if y >= _ED_P:
        return False
    y2 = (y * y) % _ED_P
    u = (y2 - 1) % _ED_P
    v = (_ED_D * y2 + 1) % _ED_P
    # Check if u/v is a quadratic residue mod p (p ≡ 5 mod 8)
    inv_v = pow(v, _ED_P - 2, _ED_P)
    x2 = (u * inv_v) % _ED_P
    if x2 == 0:
        return True
    # Legendre symbol x2^((p-1)//2) == 1
    return pow(x2, (_ED_P - 1) // 2, _ED_P) == 1

def find_pda(seeds: List[bytes], prog_id: bytes) -> Tuple[bytes, int]:
    for bump in range(255, -1, -1):
        h = hashlib.sha256()
        for s in seeds:
            h.update(s)
        h.update(bytes([bump]))
        h.update(prog_id)
        h.update(b"ProgramDerivedAddress")
        digest = h.digest()
        if not is_on_ed25519_curve(digest):
            return digest, bump
    raise RuntimeError("No PDA found")

def make_custom_feed(price: int, conf: int, pub_slot: int) -> bytes:
    f = bytearray(32)
    struct.pack_into("<I", f, 0, df.MAGIC_FEED)
    struct.pack_into("<QQQ", f, 8, price, conf, pub_slot)
    return bytes(f)

def make_pyth_feed(price: int, conf: int, expo: int, pub_time: int, post_slot: int,
                   fid: bytes = bytes(32), ver_level: int = 1) -> bytes:
    f = bytearray(134)
    struct.pack_into("<Q", f, 0, df.DISC_PYTH_V2)
    f[40] = ver_level
    f[41:73] = fid
    struct.pack_into("<q", f, 73, price)
    struct.pack_into("<Q", f, 81, conf)
    struct.pack_into("<i", f, 89, expo)
    struct.pack_into("<q", f, 93, pub_time)
    struct.pack_into("<Q", f, 125, post_slot)
    return bytes(f)

def make_chainlink_feed(ans_i128: int, decimals: int, slot: int,
                        round_id: int = 1, live_len: int = 4, live_cur: int = 2) -> bytes:
    f = bytearray(200 + max(1, live_len) * 48)
    struct.pack_into("<Q", f, 0, df.DISC_CHAINLINK)
    f[8] = 2  # version
    f[138] = decimals
    struct.pack_into("<I", f, 143, round_id)
    struct.pack_into("<I", f, 148, live_len)
    struct.pack_into("<I", f, 152, live_cur)
    if live_len > 0:
        idx = (live_cur + live_len - 1) % live_len
        off = 200 + idx * 48
        if off + 48 <= len(f):
            struct.pack_into("<Q", f, off + 0, slot)
            val = ans_i128 & ((1 << 128) - 1)
            struct.pack_into("<QQ", f, off + 16, val & 0xFFFFFFFFFFFFFFFF, (val >> 64) & 0xFFFFFFFFFFFFFFFF)
    return bytes(f)

def make_switchboard_feed(val_i128: int, std_i128: int, res_slot: int, samples: int = 3) -> bytes:
    f = bytearray(2392)
    struct.pack_into("<Q", f, 0, df.DISC_SWITCHBOARD)
    v = val_i128 & ((1 << 128) - 1)
    s = std_i128 & ((1 << 128) - 1)
    struct.pack_into("<QQ", f, 2264, v & 0xFFFFFFFFFFFFFFFF, (v >> 64) & 0xFFFFFFFFFFFFFFFF)
    struct.pack_into("<QQ", f, 2280, s & 0xFFFFFFFFFFFFFFFF, (s >> 64) & 0xFFFFFFFFFFFFFFFF)
    f[2360] = samples
    struct.pack_into("<Q", f, 2368, res_slot)
    return bytes(f)

def make_adapter_data(bump: int, feed_type: int, qfeed_type: int, flags: int,
                      core_pid: bytes, mkt_key: bytes, feed_key: bytes, feed_owner: bytes,
                      max_age: int = 100, max_conf_bps: int = 500, fund_bps: int = 20,
                      fid: bytes = bytes(32), qfeed_key: bytes = bytes(32),
                      qfeed_owner: bytes = bytes(32), qfid: bytes = bytes(32),
                      alpha_bps: int = 0, ewma_price: int = 0, max_dev_bps: int = 0,
                      hybrid: bool = False, last_base_slot: int = 0, last_base_id: int = 0) -> bytes:
    sz = 328 if hybrid else 312
    a = bytearray(sz)
    struct.pack_into("<I", a, 0, df.MAGIC_ADAPTER)
    a[4] = bump; a[5] = feed_type; a[6] = qfeed_type; a[7] = flags
    a[8:40] = core_pid
    a[40:72] = mkt_key
    a[72:104] = feed_key
    struct.pack_into("<QQQ", a, 104, max_age, max_conf_bps, fund_bps)
    a[128:160] = feed_owner
    a[160:192] = fid
    a[192:224] = qfeed_key
    a[224:256] = qfeed_owner
    a[256:288] = qfid
    struct.pack_into("<QQQ", a, 288, alpha_bps, ewma_price, max_dev_bps)
    if hybrid:
        struct.pack_into("<QQ", a, 312, last_base_slot, last_base_id)
    return bytes(a)

def gen_oracle_adapter_crank(rng: random.Random, n_rand: int) -> List[df.Case]:
    cases = []
    pid = df.PROG_IDS["oracle_adapter"]
    core_pid = df.PROG_IDS["core"]
    k_adp = df.det_key("oadp_crank:adp")
    k_dex = df.det_key("oadp_crank:dex")
    k_mkt = df.det_key("oadp_crank:mkt")
    k_feed = df.det_key("oadp_crank:feed")
    k_qfeed = df.det_key("oadp_crank:qfeed")
    k_fowner = df.det_key("oadp_crank:fowner")
    fid = df.det_key("oadp_crank:fid")

    orac_pda, bump = find_pda([b"orac", k_adp], pid)

    # Market with nonzero OI so computeCrankStep exercises clamping & funding!
    mkt_loaded = bytearray(df.make_market_data(k_dex, orac_pda, mark_price=50_000_000, last_slot=100))
    struct.pack_into("<QQQQ", mkt_loaded, 208, 1_000_000, 1_000_000, 1_000_000, 1_000_000)
    mkt_loaded_b = bytes(mkt_loaded)

    # 1. Known-good Crank for ALL 4 feed formats (Custom, PythV2, Chainlink, Switchboard)
    adp_custom = make_adapter_data(bump, 0, 0, 0, core_pid, k_mkt, k_feed, k_fowner)
    cases.append(df.Case("oadp:crank_custom_ok", "oracle_adapter", bytes([1]), [
        df.Acct(k_adp, pid, is_writable=True, data=adp_custom),
        df.Acct(k_mkt, core_pid, is_writable=True, data=mkt_loaded_b),
        df.Acct(k_feed, k_fowner, is_writable=False, data=make_custom_feed(50_200_000, 10_000, 105)),
        df.Acct(orac_pda, df.SYS_PROG_ID, is_writable=False),
        df.Acct(core_pid, df.SYS_PROG_ID, is_writable=False, is_exec=True),
    ], slot=105, unix_ts=1_700_000_000))

    # PythV2 with negative expo (-8) and positive expo (+2)
    adp_pyth = make_adapter_data(bump, 1, 0, 2, core_pid, k_mkt, k_feed, k_fowner, fid=fid)
    cases.append(df.Case("oadp:crank_pyth_neg8_ok", "oracle_adapter", bytes([1]), [
        df.Acct(k_adp, pid, is_writable=True, data=adp_pyth),
        df.Acct(k_mkt, core_pid, is_writable=True, data=mkt_loaded_b),
        df.Acct(k_feed, k_fowner, is_writable=False,
                data=make_pyth_feed(5_020_000_000, 1_000_000, -8, 1_699_999_990, 104, fid=fid)),
        df.Acct(orac_pda, df.SYS_PROG_ID, is_writable=False),
        df.Acct(core_pid, df.SYS_PROG_ID, is_writable=False, is_exec=True),
    ], slot=105, unix_ts=1_700_000_000))

    cases.append(df.Case("oadp:crank_pyth_pos2_ok", "oracle_adapter", bytes([1]), [
        df.Acct(k_adp, pid, is_writable=True, data=adp_pyth),
        df.Acct(k_mkt, core_pid, is_writable=True, data=mkt_loaded_b),
        df.Acct(k_feed, k_fowner, is_writable=False,
                data=make_pyth_feed(1, 0, 2, 1_700_000_020, 105, fid=fid)),
        df.Acct(orac_pda, df.SYS_PROG_ID, is_writable=False),
        df.Acct(core_pid, df.SYS_PROG_ID, is_writable=False, is_exec=True),
    ], slot=105, unix_ts=1_700_000_000))

    # Chainlink OCR2 with large 128-bit answer (hits divU128By64 / div128StepLoop!)
    adp_cl = make_adapter_data(bump, 2, 0, 0, core_pid, k_mkt, k_feed, k_fowner)
    big_ans = 50_150_000 * (10 ** 12)  # dec = 18 -> 50.15 * 10^18 (> 2^64!)
    cases.append(df.Case("oadp:crank_chainlink_128b_ok", "oracle_adapter", bytes([1]), [
        df.Acct(k_adp, pid, is_writable=True, data=adp_cl),
        df.Acct(k_mkt, core_pid, is_writable=True, data=mkt_loaded_b),
        df.Acct(k_feed, k_fowner, is_writable=False,
                data=make_chainlink_feed(big_ans, 18, 105, round_id=7, live_len=4, live_cur=0)),
        df.Acct(orac_pda, df.SYS_PROG_ID, is_writable=False),
        df.Acct(core_pid, df.SYS_PROG_ID, is_writable=False, is_exec=True),
    ], slot=105, unix_ts=1_700_000_000))

    # Switchboard 128-bit (hits BOTH divU128By64 and divU128By64Ceil!)
    adp_sb = make_adapter_data(bump, 3, 0, 0, core_pid, k_mkt, k_feed, k_fowner)
    sb_val = 50_123_456 * (10 ** 12) + 777
    sb_std = 10_000 * (10 ** 12) + 1
    cases.append(df.Case("oadp:crank_switchboard_128b_ok", "oracle_adapter", bytes([1]), [
        df.Acct(k_adp, pid, is_writable=True, data=adp_sb),
        df.Acct(k_mkt, core_pid, is_writable=True, data=mkt_loaded_b),
        df.Acct(k_feed, k_fowner, is_writable=False,
                data=make_switchboard_feed(sb_val, sb_std, 105, samples=3)),
        df.Acct(orac_pda, df.SYS_PROG_ID, is_writable=False),
        df.Acct(core_pid, df.SYS_PROG_ID, is_writable=False, is_exec=True),
    ], slot=105, unix_ts=1_700_000_000))

    # 2-leg ratio + EWMA + Hybrid AH
    adp_2leg = make_adapter_data(bump, 0, 0, 1 | 8, core_pid, k_mkt, k_feed, k_fowner,
                                 qfeed_key=k_qfeed, qfeed_owner=k_fowner,
                                 alpha_bps=2500, ewma_price=100_000_000, max_dev_bps=500,
                                 hybrid=True, last_base_slot=100, last_base_id=101)
    cases.append(df.Case("oadp:crank_2leg_ewma_ok", "oracle_adapter", bytes([1]), [
        df.Acct(k_adp, pid, is_writable=True, data=adp_2leg),
        df.Acct(k_mkt, core_pid, is_writable=True, data=mkt_loaded_b),
        df.Acct(k_feed, k_fowner, is_writable=False, data=make_custom_feed(101_000_000, 1000, 105)),
        df.Acct(orac_pda, df.SYS_PROG_ID, is_writable=False),
        df.Acct(core_pid, df.SYS_PROG_ID, is_writable=False, is_exec=True),
        df.Acct(k_qfeed, k_fowner, is_writable=False, data=make_custom_feed(2_000_000, 100, 105)),
    ], slot=105, unix_ts=1_700_000_000))

    # Randomized fuzzing across all 4 feed types + boundary exponents/128-bit values/slots/timestamps
    for i in range(n_rand):
        ft = rng.choice([0, 1, 2, 3])
        slot = rng.choice([101, 102, 105, 150, 200, 500])
        ts = rng.choice([0, 100, 1_700_000_000, (1 << 62), -100])
        if ft == 0:
            adp_d = make_adapter_data(bump, 0, 0, 0, core_pid, k_mkt, k_feed, k_fowner,
                                      alpha_bps=rng.choice([0, 1, 2500, 9999, 10000]),
                                      ewma_price=rng.choice([0, 50_000_000, df.MAX_PRICE]),
                                      max_dev_bps=rng.choice([0, 100, 5000, 10000]))
            fd = make_custom_feed(
                rng.choice([0, 1, 49_500_000, 50_100_000, df.MAX_PRICE, df.MAX_PRICE + 1]),
                rng.choice([0, 1, 100_000, (1 << 64) - 1]),
                rng.choice([0, 50, 100, 105, slot, slot + 1]),
            )
        elif ft == 1:
            adp_d = adp_pyth
            expo = rng.choice([-18, -19, -12, -8, -6, -1, 0, 1, 6, 7, -2147483648, 2147483647])
            p_raw = rng.choice([-1, 0, 1, 50_000_000, 5_000_000_000, (1 << 63) - 1])
            c_raw = rng.choice([0, 1, 1000, (1 << 64) - 1])
            pt = rng.choice([-1, 0, ts - 101, ts - 50, ts, ts + 29, ts + 30, ts + 31]) if ts >= 101 else ts
            fd = make_pyth_feed(p_raw, c_raw, expo, pt, rng.choice([0, slot, slot + 1]), fid=fid)
        elif ft == 2:
            adp_d = adp_cl
            dec = rng.choice([0, 5, 6, 8, 12, 18, 19, 255])
            ans = rng.choice([-1, 0, 1, 50_000_000, (50_000_000 << 64) | 12345, (1 << 127) - 1, 50_100_000 * (10 ** 12)])
            ll = rng.choice([0, 1, 2, 4])
            lc = rng.choice([0, 1, 3, 0xFFFFFFFF])
            fd = make_chainlink_feed(ans, dec, rng.choice([0, 100, slot, slot + 1]),
                                     round_id=rng.choice([0, 1, 0xFFFFFFFF]), live_len=ll, live_cur=lc)
        else:
            adp_d = adp_sb
            v128 = rng.choice([-1, 0, 1, 50_100_000 * (10 ** 12), (1 << 127) - 1])
            s128 = rng.choice([-1, 0, 1, 10_000 * (10 ** 12) + 1, (1 << 127) - 1])
            fd = make_switchboard_feed(v128, s128, rng.choice([0, 100, slot, slot + 1]),
                                       samples=rng.choice([0, 1, 5]))
        cases.append(df.Case(f"oadp:crank_rand_{i}_ft{ft}", "oracle_adapter", bytes([1]), [
            df.Acct(k_adp, pid, is_writable=True, data=adp_d),
            df.Acct(k_mkt, core_pid, is_writable=True, data=mkt_loaded_b),
            df.Acct(k_feed, k_fowner, is_writable=False, data=fd),
            df.Acct(orac_pda, df.SYS_PROG_ID, is_writable=False),
            df.Acct(core_pid, df.SYS_PROG_ID, is_writable=False, is_exec=True),
        ], slot=slot, unix_ts=ts))
    return cases

def gen_ewma_oracle(rng: random.Random, n_rand: int) -> List[df.Case]:
    cases = []
    pid = df.PROG_IDS["ewma_oracle"]
    core_pid = df.PROG_IDS["core"]
    k_cfg = df.det_key("ewo:cfg")
    k_dex = df.det_key("ewo:dex")
    k_mkt = df.det_key("ewo:mkt")
    k_feed = df.det_key("ewo:feed")
    k_fowner = df.det_key("ewo:fowner")

    ewo_pda, bump = find_pda([b"ewo", k_cfg], pid)

    # Market satisfying InitEwmaOracle birth checks: fundingCfg != 0, rawMaxMove >= 2, markPrice >= 10000
    # evBudgetOkU64: 2 * effRate * decaySlots * (markHorizonSlots + 72000) <= irrecFeeBps * 72000 * markHorizonSlots
    # Let tradeFeeBps=50, maxMoveBps=10, maxFundBps=10, decaySlots=10, markHorizonSlots=100000
    # lhs = 2*10*10*(172000) = 34_400_000; rhs = 50*72000*100000 = 360_000_000_000 -> OK!
    mkt_d = df.make_market_data(k_dex, ewo_pda, mark_price=50_000_000, last_slot=100,
                                trade_fee_bps=50, max_move_bps=10,
                                funding_cfg=(10 << 48) | (10 << 32))
    # Op 0 InitEwmaOracle (72 bytes)
    ix0 = bytearray(72)
    ix0[0] = 0; ix0[1] = bump; ix0[2] = 1  # MODE_TERMINAL
    ix0[3] = 0; ix0[4] = 0  # Custom feeds
    struct.pack_into("<H", ix0, 5, 500)  # ahBandBps
    struct.pack_into("<QQQQQQQQ", ix0, 8,
                     100, 500, 100_000, 5000, 10_000, df.MAX_PRICE, 100, 500)
    cases.append(df.Case("ewo:init_ok", "ewma_oracle", bytes(ix0), [
        df.Acct(k_cfg, pid, is_signer=True, is_writable=True, data=bytes(376)),
        df.Acct(ewo_pda, df.SYS_PROG_ID, is_writable=False),
        df.Acct(core_pid, df.SYS_PROG_ID, is_writable=False, is_exec=True),
        df.Acct(k_mkt, core_pid, is_writable=False, data=mkt_d),
        df.Acct(k_feed, k_fowner, is_writable=False, data=make_custom_feed(50_000_000, 100, 100)),
    ], slot=100))

    for i in range(n_rand):
        ix = bytearray(72)
        ix[0] = 0; ix[1] = bump if rng.random() < 0.85 else (bump ^ 1)
        ix[2] = rng.choice([0, 1, 2])
        ix[3] = rng.choice([0, 1, 2, 3, 4])
        ix[4] = rng.choice([0, 1, 2, 3, 4])
        struct.pack_into("<H", ix, 5, rng.choice([0, 1, 500, 10000, 10001, 65535]))
        struct.pack_into("<QQQQQQQQ", ix, 8,
                         rng.choice([0, 1, 100, 9000, 9001]),
                         rng.choice([0, 500, 10000, 10001]),
                         rng.choice([0, 1, 100_000, 10_000_000, 10_000_001]),
                         rng.choice([0, 100, 5000, (1 << 64) - 1]),
                         rng.choice([0, 9999, 10_000, 50_000_000]),
                         rng.choice([10_000, df.MAX_PRICE, df.MAX_PRICE + 1]),
                         rng.choice([0, 1, 100, 9000]),
                         rng.choice([0, 500, 10000]))
        cases.append(df.Case(f"ewo:rand_init_{i}", "ewma_oracle", bytes(ix), [
            df.Acct(k_cfg, pid, is_signer=True, is_writable=True, data=bytes(376)),
            df.Acct(ewo_pda, df.SYS_PROG_ID, is_writable=False),
            df.Acct(core_pid, df.SYS_PROG_ID, is_writable=False, is_exec=True),
            df.Acct(k_mkt, core_pid, is_writable=False, data=mkt_d),
            df.Acct(k_feed, k_fowner, is_writable=False, data=make_custom_feed(50_000_000, 100, 100)),
        ], slot=100))
    return cases
