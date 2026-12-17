"""
Extended differential fuzzing generators covering the remaining 5 Percolator ELFs:
  - oracle_amm_matcher (Op 0 InitOracleAmm w/ SHA-256 PDA verify, Op 2 Quote 14-arg helper + EWMA/GLFT, Op 3/4 Exit)
  - insurance_module   (Op 0 InitPool w/ SystemProgram Transfer+Allocate+Assign CPI, Op 3/4/5)
  - reward_module      (Op 0 InitReward w/ duplicate-account resolution & Token-2022 TLV, Op 1 StartEpoch)
  - incentives_module  (Op 0 InitIncentives w/ sol_try_find_program_address + genesis targets, Op 1 InitEpochPool)
  - percolator_vault   (Op 0 InitVault w/ Core InitPortfolio PDA-signed CPI, Op 5/6 Request/CancelWithdraw)
Plus targeted compiler/runtime edge probes (duplicate accounts, max accounts, extreme 128-bit values,
negative timestamps, u64::MAX slots, boundary spreads/fees).
"""
import random
import struct
from typing import List
import diff_fuzz as df
import fuzz_extra as fe

SPL_TOKEN_PROG = bytes.fromhex("06ddf6e1d765a193d9cbe146ceeb79ac1cb485ed5f5b37913a8cf5857eff00a9")
TOKEN_2022_PROG = bytes.fromhex("06ddf6e1ee758fde18425dbce46ccddab61afc4d83b90d27febdf928d8a18bfc")

MAGIC_INS_POOL = 0x50534E49  # "INSP"
MAGIC_INS_REC = 0x52534E49   # "INSR"
MAGIC_REWM = 0x4D574552      # "REWM"
MAGIC_PVAULT = 0x544C5650    # "PVLT"
MAGIC_PVREC = 0x524C5650     # "PVLR"
MAGIC_INCG = 0x47434E49      # "INCG"
MAGIC_INCT = 0x54434E49      # "INCT"

def make_spl_mint(supply: int = 1_000_000_000, decimals: int = 6, mint_auth: bytes = None,
                  freeze_auth: bytes = None) -> bytes:
    m = bytearray(82)
    if mint_auth is not None:
        struct.pack_into("<I", m, 0, 1)
        m[4:36] = mint_auth
    struct.pack_into("<Q", m, 36, supply)
    m[44] = decimals
    m[45] = 1  # is_initialized
    if freeze_auth is not None:
        struct.pack_into("<I", m, 46, 1)
        m[50:82] = freeze_auth
    return bytes(m)

def make_spl_token_acc(mint: bytes, owner: bytes, amount: int = 0) -> bytes:
    a = bytearray(165)
    a[0:32] = mint
    a[32:64] = owner
    struct.pack_into("<Q", a, 64, amount)
    a[108] = 1  # AccountState::Initialized
    return bytes(a)

def make_amm_ctx(lp_pfl: bytes, dex: bytes, perc_prog: bytes, feed_key: bytes, feed_owner: bytes,
                 mid: int = 1, base_sp: int = 30, red_sp: int = 10, max_skew: int = 20,
                 impact: int = 50, conf_mult: int = 15000, max_util: int = 10000,
                 quad: int = 25, vol_mult: int = 100, ewma_decay: int = 50,
                 max_inv: int = 50_000_000, max_fill: int = 10_000_000,
                 mark_p: int = 50_000_000, feed_type: int = 0, cooldown: int = 100,
                 exit_req: int = 0, exit_unl: int = 0) -> bytes:
    d = bytearray(1856)
    struct.pack_into("<I", d, 0, df.MAGIC_MRET)
    struct.pack_into("<I", d, 4, 0)
    d[80:112] = lp_pfl
    d[112:144] = dex
    struct.pack_into("<QQQ", d, 144, base_sp, red_sp, max_skew)
    d[168] = 0  # paused
    d[169] = 1  # allowedCount
    struct.pack_into("<HHH", d, 170, 5, 20, 10)  # crossBeta, toxicFlowMax, basisSurcharge
    struct.pack_into("<Q", d, 176, mid)
    struct.pack_into("<QQQ", d, 240, impact, conf_mult, max_util)
    struct.pack_into("<HHH", d, 264, quad, vol_mult, ewma_decay)
    d[272:304] = perc_prog
    struct.pack_into("<QQQQ", d, 304, cooldown, 100, exit_req, exit_unl)
    struct.pack_into("<Q", d, 368, 100)  # lastRewardSlot
    struct.pack_into("<Q", d, 376, 500_000_000)  # minEquity
    # Slot 0 @ 384 (stride 184)
    s = 384
    d[s + 0] = feed_type
    d[s + 1] = 0  # flags
    d[s + 2] = 0  # corrGroup
    struct.pack_into("<HH", d, s + 4, 10, 1000)  # tradeFeeBps, imBps
    struct.pack_into("<QQQQ", d, s + 8, max_inv, max_fill, 100, 500)
    d[s + 40:s + 72] = feed_key
    d[s + 72:s + 104] = feed_owner
    struct.pack_into("<QQ", d, s + 136, mark_p, 100)  # lastFeedPrice, lastQuoteSlot
    struct.pack_into("<II", d, s + 152, 0, 1_000_000)  # volEwmaBps, flowEwmaBiased = FLOW_ZERO
    struct.pack_into("<Q", d, s + 176, 1_000_000)  # minMm
    return bytes(d)

def gen_oracle_amm_matcher(rng: random.Random, n_rand: int) -> List[df.Case]:
    cases = []
    pid = df.PROG_IDS["oracle_amm_matcher"]
    core_pid = df.PROG_IDS["core"]
    oadp_pid = df.PROG_IDS["oracle_adapter"]

    k_ctx = df.det_key("oamm:ctx")
    k_dex = df.det_key("oamm:dex")
    k_mkt = df.det_key("oamm:mkt")
    k_adp = df.det_key("oamm:adp")
    k_feed = df.det_key("oamm:feed")
    k_fowner = df.det_key("oamm:fowner")
    k_lp_pfl = df.det_key("oamm:lp_pfl")
    k_lp_own = df.det_key("oamm:lp_own")

    orac_pda, bump = fe.find_pda([b"orac", k_adp], oadp_pid)
    mkt_d = df.make_market_data(k_dex, orac_pda, mid=1, mark_price=50_000_000, last_slot=100)
    adp_d = fe.make_adapter_data(bump, 0, 0, 0, core_pid, k_mkt, k_feed, k_fowner)
    lp_pfl_d = bytearray(df.make_pfl_data(k_dex, k_lp_own, 1, 500_000_000))
    lp_pfl_d[112:144] = k_ctx  # matcherCtx = ctx

    # Known-good Op 0 InitOracleAmm (nMkts=1 -> ix = 64 + 80 + 8 = 152 bytes)
    ix0 = bytearray(152)
    ix0[0] = 0; ix0[1] = 0; ix0[2] = 1
    struct.pack_into("<QQQQQQ", ix0, 4, 30, 10, 20, 50, 15000, 10000)
    struct.pack_into("<HHHHHH", ix0, 52, 5, 20, 10, 25, 100, 50)
    # Market descriptor 0 @ 64 (80 bytes)
    ix0[64 + 0] = 0  # feedType = Custom
    ix0[64 + 1] = 0  # flags
    ix0[64 + 2] = 0  # corrGroup
    struct.pack_into("<QQQQQ", ix0, 64 + 8, 1, 50_000_000, 10_000_000, 100, 500)
    struct.pack_into("<Q", ix0, 144, 100)  # cooldownSlots
    cases.append(df.Case("oamm:init_ok", "oracle_amm_matcher", bytes(ix0), [
        df.Acct(k_ctx, pid, is_signer=True, is_writable=True, data=bytes(1856)),
        df.Acct(k_lp_pfl, core_pid, is_writable=False, data=bytes(lp_pfl_d)),
        df.Acct(core_pid, df.SYS_PROG_ID, is_writable=False, is_exec=True),
        df.Acct(k_feed, k_fowner, is_writable=False, data=fe.make_custom_feed(50_000_000, 10_000, 105)),
        df.Acct(k_mkt, core_pid, is_writable=False, data=mkt_d),
        df.Acct(k_adp, oadp_pid, is_writable=False, data=adp_d),
    ], slot=105))

    # Known-good Op 2 Quote (exercises 14-arg oracleAmmQuoteBody, GLFT quad impact, EWMA, 128-bit mulDiv!)
    ctx_init = make_amm_ctx(k_lp_pfl, k_dex, core_pid, k_feed, k_fowner)
    for taker_long in [0, 1]:
        ix2 = bytearray(80)
        ix2[0] = 2; ix2[1] = 1
        struct.pack_into("<Q", ix2, 24, 77 + taker_long)
        ix2[32] = 0  # mode=open
        ix2[33] = taker_long
        ix2[34] = 0  # isRamping
        struct.pack_into("<Q", ix2, 40, 1)           # mid
        struct.pack_into("<Q", ix2, 48, 2_000_000)   # maxQty
        struct.pack_into("<Q", ix2, 64, 50_000_000)  # markP
        struct.pack_into("<Q", ix2, 72, 500)         # maxMove
        cases.append(df.Case(f"oamm:quote_ok_side{taker_long}", "oracle_amm_matcher", bytes(ix2), [
            df.Acct(k_ctx, pid, is_writable=True, data=ctx_init),
            df.Acct(k_feed, k_fowner, is_writable=False, data=fe.make_custom_feed(50_100_000, 15_000, 105)),
            df.Acct(k_lp_pfl, core_pid, is_writable=False, data=bytes(lp_pfl_d)),
        ], slot=105))

    # Known-good Op 3 RequestAmmExit + Op 4 CancelAmmExit
    cases.append(df.Case("oamm:req_exit_ok", "oracle_amm_matcher", bytes([3]), [
        df.Acct(k_ctx, pid, is_writable=True, data=ctx_init),
        df.Acct(k_lp_pfl, core_pid, is_writable=False, data=bytes(lp_pfl_d)),
        df.Acct(k_lp_own, df.SYS_PROG_ID, is_signer=True, is_writable=False),
    ], slot=150))

    ctx_exiting = make_amm_ctx(k_lp_pfl, k_dex, core_pid, k_feed, k_fowner, exit_req=150, exit_unl=250)
    cases.append(df.Case("oamm:cancel_exit_ok", "oracle_amm_matcher", bytes([4]), [
        df.Acct(k_ctx, pid, is_writable=True, data=ctx_exiting),
        df.Acct(k_lp_pfl, core_pid, is_writable=False, data=bytes(lp_pfl_d)),
        df.Acct(k_lp_own, df.SYS_PROG_ID, is_signer=True, is_writable=False),
    ], slot=160))

    # Random fuzzing of Op 2 Quote with extreme spreads, vol/flow EWMA, inventory, prices, slots!
    for i in range(n_rand):
        ctx_r = make_amm_ctx(
            k_lp_pfl, k_dex, core_pid, k_feed, k_fowner,
            base_sp=rng.choice([1, 30, 500, 10000]),
            red_sp=rng.choice([0, 10, 100]),
            max_skew=rng.choice([0, 20, 500]),
            impact=rng.choice([0, 50, 10000]),
            conf_mult=rng.choice([10000, 25000, 50000]),
            max_util=rng.choice([1, 10000, 20000]),
            quad=rng.choice([0, 25, 10000]),
            vol_mult=rng.choice([0, 100, 50000]),
            ewma_decay=rng.choice([0, 1, 50, 65535]),
            max_inv=rng.choice([1, 50_000_000, (1 << 60)]),
            max_fill=rng.choice([1, 10_000_000, (1 << 60)]),
            mark_p=rng.choice([1, 50_000_000, df.MAX_PRICE]),
        )
        ix2 = bytearray(80)
        ix2[0] = 2; ix2[1] = rng.choice([0, 1, 1, 1, 2])
        struct.pack_into("<Q", ix2, 24, rng.getrandbits(64))
        ix2[32] = rng.choice([0, 1, 4, 2])
        ix2[33] = rng.choice([0, 1])
        ix2[34] = rng.choice([0, 1])
        struct.pack_into("<Q", ix2, 40, rng.choice([0, 1, 1, 1, 2]))
        struct.pack_into("<Q", ix2, 48, rng.choice([0, 1, 2_000_000, (1 << 62), (1 << 64) - 1]))
        struct.pack_into("<Q", ix2, 64, rng.choice([0, 1, 49_000_000, 50_000_000, df.MAX_PRICE, df.MAX_PRICE + 1]))
        struct.pack_into("<Q", ix2, 72, rng.choice([0, 1, 500, 10000, (1 << 64) - 1]))
        slot = rng.choice([100, 105, 150, 1000, (1 << 63)])
        fp = rng.choice([0, 1, 49_500_000, 50_100_000, df.MAX_PRICE])
        fc = rng.choice([0, 1, 15_000, 1_000_000, (1 << 64) - 1])
        cases.append(df.Case(f"oamm:rand_q_{i}", "oracle_amm_matcher", bytes(ix2), [
            df.Acct(k_ctx, pid, is_writable=True, data=ctx_r),
            df.Acct(k_feed, k_fowner, is_writable=False, data=fe.make_custom_feed(fp, fc, min(slot, 105))),
            df.Acct(k_lp_pfl, core_pid, is_writable=False, data=bytes(lp_pfl_d)),
        ], slot=slot))
    return cases

def gen_insurance_module(rng: random.Random, n_rand: int) -> List[df.Case]:
    cases = []
    pid = df.PROG_IDS["insurance_module"]
    core_pid = df.PROG_IDS["core"]
    k_payer = df.det_key("ins:payer")
    k_dex = df.det_key("ins:dex")
    k_mkt = df.det_key("ins:mkt")
    k_mint = df.det_key("ins:mint")
    k_vault = df.det_key("ins:vault")
    k_orac = df.det_key("ins:orac")

    cooldown = 100
    wdelay = 0
    pool_pda, bump = fe.find_pda([b"ins_pool", k_mkt, struct.pack("<Q", cooldown)], pid)

    dex_d = df.make_dex_data(k_mint, k_vault)
    mkt_d = bytearray(df.make_market_data(k_dex, k_orac, mid=1))
    # MktOff.insuranceAuth = 368
    mkt_d[368:400] = pool_pda

    # Known-good Op 0 InitPool (exercises SystemProgram Transfer + PDA-signed Allocate + Assign CPIs!)
    ix0 = bytearray(18)
    ix0[0] = 0; ix0[1] = bump
    struct.pack_into("<QQ", ix0, 2, cooldown, 5_000_000)
    cases.append(df.Case("ins:init_pool_ok", "insurance_module", bytes(ix0), [
        df.Acct(pool_pda, df.SYS_PROG_ID, lamports=0, is_writable=True, data=b""),
        df.Acct(k_payer, df.SYS_PROG_ID, lamports=10_000_000_000, is_signer=True, is_writable=True),
        df.Acct(k_mkt, core_pid, is_writable=False, data=bytes(mkt_d)),
        df.Acct(k_dex, core_pid, is_writable=False, data=dex_d),
        df.Acct(k_mint, SPL_TOKEN_PROG, is_writable=False, data=make_spl_mint()),
        df.Acct(core_pid, df.SYS_PROG_ID, is_writable=False, is_exec=True),
        df.Acct(df.SYS_PROG_ID, df.SYS_PROG_ID, is_writable=False, is_exec=True),
    ], slot=100))

    # Random fuzzing of Op 0 InitPool (cooldown/wdelay/kind/rent boundaries, bump mismatches, pre-funded lamports)
    for i in range(n_rand):
        cd = rng.choice([0, 1, 100, 216_000, 216_001, (1 << 64) - 1])
        wd = rng.choice([0, 0, 1, 50, 1_512_000, 1_512_001])
        kind = rng.choice([0, 0, 1, 2])
        rent = rng.choice([0, 2_060_159, 2_060_160, 5_000_000, (1 << 64) - 1])
        tag = b"ins_pool" if kind == 0 else b"buf_pool"
        seeds = [tag, k_mkt, struct.pack("<Q", cd)]
        if wd > 0:
            seeds.append(struct.pack("<Q", wd))
        pda, b = fe.find_pda(seeds, pid)
        m_var = bytearray(mkt_d)
        off_auth = 368 if kind == 0 else 408
        if off_auth + 32 <= len(m_var):
            m_var[off_auth:off_auth + 32] = pda
        ix = bytearray(27)
        ix[0] = 0; ix[1] = b if rng.random() < 0.85 else (b ^ 1)
        struct.pack_into("<QQQ", ix, 2, cd, rent, wd)
        ix[26] = kind
        pre_lam = rng.choice([0, 1, 2_060_160, 5_000_000])
        cases.append(df.Case(f"ins:rand_init_{i}", "insurance_module", bytes(ix), [
            df.Acct(pda, df.SYS_PROG_ID, lamports=pre_lam, is_writable=True, data=b""),
            df.Acct(k_payer, df.SYS_PROG_ID, lamports=10_000_000_000, is_signer=True, is_writable=True),
            df.Acct(k_mkt, core_pid, is_writable=False, data=bytes(m_var)),
            df.Acct(k_dex, core_pid, is_writable=False, data=dex_d),
            df.Acct(k_mint, SPL_TOKEN_PROG, is_writable=False, data=make_spl_mint()),
            df.Acct(core_pid, df.SYS_PROG_ID, is_writable=False, is_exec=True),
            df.Acct(df.SYS_PROG_ID, df.SYS_PROG_ID, is_writable=False, is_exec=True),
        ], slot=100))
    return cases

def gen_percolator_vault(rng: random.Random, n_rand: int) -> List[df.Case]:
    cases = []
    pid = df.PROG_IDS["percolator_vault"]
    core_pid = df.PROG_IDS["core"]
    oamm_pid = df.PROG_IDS["oracle_amm_matcher"]

    k_vault = df.det_key("pv:vault")
    k_payer = df.det_key("pv:payer")
    k_dex = df.det_key("pv:dex")
    k_vpfl = df.det_key("pv:vpfl")
    k_ftok = df.det_key("pv:ftok")
    k_mint = df.det_key("pv:mint")
    k_dvault = df.det_key("pv:dvault")

    vauth_pda, bump = fe.find_pda([b"pvlt", k_vault], pid)
    dex_d = df.make_dex_data(k_mint, k_dvault)
    ftok_d = make_spl_token_acc(k_mint, vauth_pda, 0)

    # Known-good Op 0 InitVault (exercises PDA-signed CPI into core::InitPortfolio!)
    ix0 = bytearray(44)
    ix0[0] = 0; ix0[1] = bump; ix0[2] = 1
    struct.pack_into("<QQQ", ix0, 4, 100, 1_000_000_000, 1_000_000)
    struct.pack_into("<QQ", ix0, 28, 1, 50)  # allowedMarket[0]=1, withdrawDelay=50
    cases.append(df.Case("pv:init_vault_ok", "percolator_vault", bytes(ix0), [
        df.Acct(k_vault, pid, is_signer=True, is_writable=True, data=bytes(304)),
        df.Acct(k_payer, df.SYS_PROG_ID, is_writable=False),
        df.Acct(k_dex, core_pid, is_writable=True, data=dex_d),
        df.Acct(k_vpfl, core_pid, is_writable=True, data=bytes(976)),
        df.Acct(vauth_pda, df.SYS_PROG_ID, is_writable=False),
        df.Acct(k_ftok, SPL_TOKEN_PROG, is_writable=False, data=ftok_d),
        df.Acct(core_pid, df.SYS_PROG_ID, is_writable=False, is_exec=True),
        df.Acct(oamm_pid, df.SYS_PROG_ID, is_writable=False, is_exec=True),
    ], slot=100))

    for i in range(n_rand):
        n_al = rng.choice([0, 1, 2, 8, 9])
        ix = bytearray(28 + max(1, min(n_al, 8)) * 8 + 8)
        ix[0] = 0; ix[1] = bump if rng.random() < 0.85 else (bump ^ 1); ix[2] = n_al
        struct.pack_into("<QQQ", ix, 4,
                         rng.choice([0, 100, 216_000, 216_001]),
                         rng.choice([0, 999_999, 1_000_000, (1 << 64) - 1]),
                         rng.choice([0, 999_999, 1_000_000, 5_000_000]))
        for j in range(min(n_al, 8)):
            struct.pack_into("<Q", ix, 28 + j * 8, j + 1)
        struct.pack_into("<Q", ix, len(ix) - 8, rng.choice([0, 50, 1_512_000, 1_512_001]))
        cases.append(df.Case(f"pv:rand_init_{i}", "percolator_vault", bytes(ix), [
            df.Acct(k_vault, pid, is_signer=True, is_writable=True, data=bytes(304)),
            df.Acct(k_payer, df.SYS_PROG_ID, is_writable=False),
            df.Acct(k_dex, core_pid, is_writable=True, data=dex_d),
            df.Acct(k_vpfl, core_pid, is_writable=True, data=bytes(976)),
            df.Acct(vauth_pda, df.SYS_PROG_ID, is_writable=False),
            df.Acct(k_ftok, SPL_TOKEN_PROG, is_writable=False, data=ftok_d),
            df.Acct(core_pid, df.SYS_PROG_ID, is_writable=False, is_exec=True),
            df.Acct(oamm_pid, df.SYS_PROG_ID, is_writable=False, is_exec=True),
        ], slot=100))
    return cases

def gen_incentives_module(rng: random.Random, n_rand: int) -> List[df.Case]:
    cases = []
    pid = df.PROG_IDS["incentives_module"]
    gov_pid = df.PROG_IDS["governance_module"]
    k_cfg = df.det_key("inc:cfg")
    k_mint = df.det_key("inc:mint")
    k_realm = df.det_key("inc:realm")
    k_tkey = df.det_key("inc:tkey")
    k_rprog = df.PROG_IDS["percolator_vault"]

    inc_mint_pda, _ = fe.find_pda([b"incm", k_cfg], pid)
    tgt_pda, _ = fe.find_pda([b"inct", k_cfg, k_tkey], pid)
    mint_d = make_spl_mint(supply=0, decimals=6, mint_auth=inc_mint_pda, freeze_auth=None)

    # Known-good Op 0 InitIncentives (113B, exercises sol_try_find_program_address!)
    ix0 = bytearray(113)
    ix0[0] = 0
    struct.pack_into("<QQQQQQ", ix0, 1, 1_000_000, 100_000, 5_000_000, 1000, 1, 16)
    ix0[49:81] = gov_pid
    ix0[81:113] = k_realm
    cases.append(df.Case("inc:init_ok", "incentives_module", bytes(ix0), [
        df.Acct(k_cfg, pid, is_signer=True, is_writable=True, data=bytes(208)),
        df.Acct(k_mint, SPL_TOKEN_PROG, is_writable=False, data=mint_d),
        df.Acct(SPL_TOKEN_PROG, df.SYS_PROG_ID, is_writable=False, is_exec=True),
    ], slot=100))

    # Known-good Op 0 with 1 genesis target (114 + 73 = 187B, exercises initGenesisBound15 + 2x sol_try_find_program_address!)
    ix0g = bytearray(187)
    ix0g[0:113] = ix0
    ix0g[113] = 1
    ix0g[114] = 0  # kind = Vault
    ix0g[115:147] = k_tkey
    ix0g[147:179] = k_rprog
    struct.pack_into("<Q", ix0g, 179, 5000)
    cases.append(df.Case("inc:init_genesis1_ok", "incentives_module", bytes(ix0g), [
        df.Acct(k_cfg, pid, is_signer=True, is_writable=True, data=bytes(208)),
        df.Acct(k_mint, SPL_TOKEN_PROG, is_writable=False, data=mint_d),
        df.Acct(SPL_TOKEN_PROG, df.SYS_PROG_ID, is_writable=False, is_exec=True),
        df.Acct(tgt_pda, pid, is_writable=True, data=bytes(144)),
    ], slot=100))

    for i in range(n_rand):
        ix = bytearray(113)
        ix[0] = 0
        init_m = rng.choice([0, 1, 1_000_000, (1 << 64) - 1])
        ramp = rng.choice([0, 1, 100_000, (1 << 64) - 1])
        term = rng.choice([0, 1, 5_000_000, (1 << 64) - 1])
        elen = rng.choice([0, 1, 2, 1000, (1 << 64) - 1])
        delay = rng.choice([0, 1, 10, (1 << 64) - 1])
        maxt = rng.choice([0, 1, 16, 1024, 1025])
        struct.pack_into("<QQQQQQ", ix, 1, init_m, ramp, term, elen, delay, maxt)
        ix[49:81] = gov_pid
        ix[81:113] = k_realm
        cases.append(df.Case(f"inc:rand_init_{i}", "incentives_module", bytes(ix), [
            df.Acct(k_cfg, pid, is_signer=True, is_writable=True, data=bytes(208)),
            df.Acct(k_mint, SPL_TOKEN_PROG, is_writable=False, data=mint_d),
            df.Acct(SPL_TOKEN_PROG, df.SYS_PROG_ID, is_writable=False, is_exec=True),
        ], slot=rng.choice([0, 100, (1 << 64) - 1])))
    return cases

def gen_reward_module(rng: random.Random, n_rand: int) -> List[df.Case]:
    cases = []
    pid = df.PROG_IDS["reward_module"]
    core_pid = df.PROG_IDS["core"]
    k_cfg = df.det_key("rew:cfg")
    k_admin = df.det_key("rew:admin")
    k_dex = df.det_key("rew:dex")
    k_mkt = df.det_key("rew:mkt")
    k_qmint = df.det_key("rew:qmint")
    k_qvault = df.det_key("rew:qvault")
    k_tmint = df.det_key("rew:tmint")
    k_tesc = df.det_key("rew:tesc")
    k_dvault = df.det_key("rew:dvault")
    k_orac = df.det_key("rew:orac")

    rew_pda, bump = fe.find_pda([b"rewm", k_cfg], pid)
    dex_d = df.make_dex_data(k_qmint, k_dvault)
    mkt_d = bytearray(df.make_market_data(k_dex, k_orac, mid=1))
    # MktOff.rewardRecipient = 312
    mkt_d[312:344] = rew_pda

    # Known-good Op 0 InitReward (exercises duplicate targetTokProg == quoteTokProg ABI resolution + SHA-256 PDA check!)
    ix0 = bytearray(28)
    ix0[0] = 0; ix0[1] = bump; ix0[2] = 0  # burnMode = 0
    struct.pack_into("<QQQ", ix0, 4, 1000, 1_000_000, 1_000_000)
    accts_init = [
        df.Acct(k_cfg, pid, is_signer=True, is_writable=True, data=bytes(400)),
        df.Acct(k_admin, df.SYS_PROG_ID, is_writable=False),
        df.Acct(core_pid, df.SYS_PROG_ID, is_writable=False, is_exec=True),
        df.Acct(k_dex, core_pid, is_writable=False, data=dex_d),
        df.Acct(k_mkt, core_pid, is_writable=False, data=bytes(mkt_d)),
        df.Acct(rew_pda, df.SYS_PROG_ID, is_writable=False),
        df.Acct(k_qmint, SPL_TOKEN_PROG, is_writable=False, data=make_spl_mint(decimals=6)),
        df.Acct(k_qvault, SPL_TOKEN_PROG, is_writable=False, data=make_spl_token_acc(k_qmint, rew_pda, 0)),
        df.Acct(SPL_TOKEN_PROG, df.SYS_PROG_ID, is_writable=False, is_exec=True),
        df.Acct(k_tmint, SPL_TOKEN_PROG, is_writable=False, data=make_spl_mint(decimals=6)),
        df.Acct(k_tesc, SPL_TOKEN_PROG, is_writable=False, data=make_spl_token_acc(k_tmint, rew_pda, 0)),
        df.Acct(SPL_TOKEN_PROG, df.SYS_PROG_ID, is_writable=False, is_exec=True),  # dup of idx 8!
    ]
    cases.append(df.Case("rew:init_ok", "reward_module", bytes(ix0), accts_init, slot=100))

    # Also test same targetMint == quoteMint (BOTH idx 9 dup of 6 AND idx 11 dup of 8!)
    accts_same = list(accts_init)
    accts_same[9] = df.Acct(k_qmint, SPL_TOKEN_PROG, is_writable=False, data=make_spl_mint(decimals=6))
    accts_same[10] = df.Acct(k_tesc, SPL_TOKEN_PROG, is_writable=False, data=make_spl_token_acc(k_qmint, rew_pda, 0))
    cases.append(df.Case("rew:init_same_mint_ok", "reward_module", bytes(ix0), accts_same, slot=100))

    for i in range(n_rand):
        ix = bytearray(28)
        ix[0] = 0; ix[1] = bump if rng.random() < 0.85 else (bump ^ 1)
        ix[2] = rng.choice([0, 1, 2])
        struct.pack_into("<QQQ", ix, 4,
                         rng.choice([0, 1, 1000, (1 << 64) - 1]),
                         rng.choice([0, 1, 1_000_000, (1 << 64) - 1]),
                         rng.choice([0, 1, 1_000_000, 1_000_000_000_000, (1 << 64) - 1]))
        cases.append(df.Case(f"rew:rand_init_{i}", "reward_module", bytes(ix), accts_init, slot=100))
    return cases
