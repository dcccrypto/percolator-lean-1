#!/usr/bin/env python3
"""
Differential fuzzer comparing:
  1. Lean reference model (`diff-model`: Percolator.*.entrypoint on LeanSVM.Verify.World.serializeTx)
  2. Compiled sBPF v3 ELF in LiteSVM / Agave 4.x (`diff_runner`)
"""
import argparse
import hashlib
import json
import os
import random
import struct
import subprocess
import sys
import time
from dataclasses import dataclass, field
from typing import Dict, List, Optional, Tuple

# Deterministic 32-byte program IDs for all 12 Percolator programs
PROG_NAMES = [
    "evil_matcher",
    "matcher",
    "limit_matcher",
    "oracle_adapter",
    "ewma_oracle",
    "oracle_amm_matcher",
    "governance_module",
    "incentives_module",
    "insurance_module",
    "reward_module",
    "percolator_vault",
    "core",
]

ELF_FILES = {
    "evil_matcher": "evil_matcher.so",
    "matcher": "matcher.so",
    "limit_matcher": "limit_matcher.so",
    "oracle_adapter": "oracle_adapter.so",
    "ewma_oracle": "ewma_oracle.so",
    "oracle_amm_matcher": "oracle_amm_matcher.so",
    "governance_module": "governance_module.so",
    "incentives_module": "incentives_module.so",
    "insurance_module": "insurance_module.so",
    "reward_module": "reward_module.so",
    "percolator_vault": "percolator_vault.so",
    "core": "percolator.so",
}

def det_key(tag: str) -> bytes:
    return hashlib.sha256(f"gem-diff-fuzz:{tag}".encode()).digest()

PROG_IDS: Dict[str, bytes] = {name: det_key(f"prog:{name}") for name in PROG_NAMES}
SYS_PROG_ID = bytes(32)

# Layout constants (verified against Percolator/Layout.lean)
MAGIC_DEX = 0x58454450       # "PDEX"
MAGIC_MARKET = 0x50544B4D    # "MKTP"
MAGIC_PFL = 0x4F4C4650       # "PFLO"
MAGIC_MRET = 0x5445524D      # "MRET"
MAGIC_ADAPTER = 0x5044414F   # "OADP"
MAGIC_FEED = 0x44454546      # "FEED"
MAGIC_EWMA = 0x4F415745      # "EWAO"
MAGIC_GOV_REALM = 0x4C525647 # "GVRL"
MAGIC_GOV_ESCROW = 0x53455647
MAGIC_GOV_PROP = 0x50525647
MAGIC_GOV_VOTE = 0x54565647

DISC_PYTH_V2 = 0xCDF47E9D6323F122
DISC_CHAINLINK = 0x754981804245B360
DISC_SWITCHBOARD = 0x28DBD70AC46C1BC4

MAX_PRICE = 1_000_000_000_000
BPS_DEN = 10_000
POS_SCALE = 1_000_000
ADL_ONE = 1_000_000_000
K_ZERO = 0x4000000000000000
PREM_ZERO = 0x4000000000000000
RENT_LAMPORTS = 10_000_000_000

U64_BOUNDARIES = [
    0, 1, 2, 3, 7, 8, 9, 15, 16, 31, 32, 63, 64, 127, 128, 255, 256,
    999, 1000, 9999, 10000, 10001, 65535, 65536,
    999_999, 1_000_000, 1_000_001,
    0x7FFFFFFF, 0x80000000, 0x80000001, 0xFFFFFFFF, 0x100000000,
    MAX_PRICE - 1, MAX_PRICE, MAX_PRICE + 1,
    (1 << 63) - 1, 1 << 63, (1 << 63) + 1,
    (1 << 64) - 2, (1 << 64) - 1,
]

def hex_or_dash(b: bytes) -> str:
    return "-" if not b else b.hex()

@dataclass
class Acct:
    key: bytes
    owner: bytes
    lamports: int = RENT_LAMPORTS
    is_signer: bool = False
    is_writable: bool = True
    is_exec: bool = False
    data: bytes = b""

@dataclass
class Case:
    label: str
    prog: str
    ix_data: bytes
    accts: List[Acct]
    slot: int = 100
    unix_ts: int = 1_700_000_000

    def to_wire(self) -> str:
        pid = PROG_IDS[self.prog]
        parts = [
            self.prog,
            pid.hex(),
            str(self.slot),
            str(self.unix_ts),
            hex_or_dash(self.ix_data),
            str(len(self.accts)),
        ]
        for a in self.accts:
            parts.extend([
                a.key.hex(),
                a.owner.hex(),
                str(a.lamports),
                "1" if a.is_signer else "0",
                "1" if a.is_writable else "0",
                "1" if a.is_exec else "0",
                hex_or_dash(a.data),
            ])
        return " ".join(parts)

def parse_resp(line: str) -> Tuple[str, List[Tuple[int, bytes]]]:
    toks = line.strip().split()
    if not toks:
        return ("EMPTY", [])
    status = toks[0]
    if len(toks) < 2:
        return (status, [])
    n = int(toks[1])
    accts = []
    for i in range(n):
        lam = int(toks[2 + 2 * i])
        h = toks[3 + 2 * i]
        data = b"" if h == "-" else bytes.fromhex(h)
        accts.append((lam, data))
    return (status, accts)

def diff_bytes(a: bytes, b: bytes) -> str:
    if len(a) != len(b):
        return f"len {len(a)} != {len(b)}"
    diffs = []
    for i in range(len(a)):
        if a[i] != b[i]:
            diffs.append(f"@{i}:lean=0x{a[i]:02x}/elf=0x{b[i]:02x}")
            if len(diffs) >= 8:
                diffs.append("...")
                break
    return ", ".join(diffs)

class DualRunner:
    def __init__(self, lean_bin: str, rust_bin: str, build_dir: str, progs: List[str]):
        lean_cmd = [lean_bin]
        rust_cmd = [rust_bin]
        for p in progs:
            elf_path = os.path.join(build_dir, ELF_FILES[p])
            if not os.path.exists(elf_path):
                raise FileNotFoundError(f"Missing ELF: {elf_path}")
            pid_hex = PROG_IDS[p].hex()
            lean_cmd.extend(["--prog", f"{p}={pid_hex}"])
            rust_cmd.extend(["--prog", f"{p}={pid_hex}={elf_path}"])
        self.lean_proc = subprocess.Popen(
            lean_cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, bufsize=1
        )
        self.rust_proc = subprocess.Popen(
            rust_cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, bufsize=1
        )

    def run_case(self, case: Case) -> Tuple[str, str, Optional[str]]:
        wire = case.to_wire()
        self.lean_proc.stdin.write(wire + "\n")
        self.lean_proc.stdin.flush()
        self.rust_proc.stdin.write(wire + "\n")
        self.rust_proc.stdin.flush()

        l_line = self.lean_proc.stdout.readline()
        r_line = self.rust_proc.stdout.readline()
        if not l_line:
            err = self.lean_proc.stderr.read()
            raise RuntimeError(f"Lean runner EOF on {case.label}: {err}")
        if not r_line:
            err = self.rust_proc.stderr.read()
            raise RuntimeError(f"Rust runner EOF on {case.label}: {err}")

        l_st, l_accts = parse_resp(l_line)
        r_st, r_accts = parse_resp(r_line)

        if l_st != r_st:
            return l_st, r_st, f"STATUS MISMATCH: lean={l_st} vs elf={r_st}"
        if l_st == "OK":
            if len(l_accts) != len(r_accts):
                return l_st, r_st, f"ACCT COUNT MISMATCH: {len(l_accts)} vs {len(r_accts)}"
            for i, ((ll, ld), (rl, rd)) in enumerate(zip(l_accts, r_accts)):
                if ll != rl:
                    return l_st, r_st, f"ACCT[{i}] LAMPORTS MISMATCH: lean={ll} vs elf={rl}"
                if ld != rd:
                    return l_st, r_st, f"ACCT[{i}] DATA MISMATCH: {diff_bytes(ld, rd)}"
        return l_st, r_st, None

    def close(self):
        for p in (self.lean_proc, self.rust_proc):
            try:
                p.stdin.close()
                p.wait(timeout=3)
            except Exception:
                p.kill()

# =============================================================================
# Generators
# =============================================================================

def gen_evil_matcher(rng: random.Random, n_rand: int) -> List[Case]:
    cases = []
    pid = PROG_IDS["evil_matcher"]
    k_ctx = det_key("evil:ctx")
    k_extra = det_key("evil:extra")

    # Known-good across all 8 attack modes (with writable extra for mode 7) + invalid mode 8
    for mode_atk in range(10):
        ctx_data = bytearray(64)
        ctx_data[48] = mode_atk
        ix = bytearray(80)
        struct.pack_into("<Q", ix, 24, 42 + mode_atk)  # reqSeq
        ix[32] = mode_atk % 5                          # mode
        ix[33] = mode_atk % 2                          # takerIsLong
        struct.pack_into("<Q", ix, 48, 1000)           # maxQty
        struct.pack_into("<Q", ix, 56, 50_000_000)     # limitPrice
        struct.pack_into("<Q", ix, 64, 50_000_000)     # markP
        accts = [
            Acct(k_ctx, pid, data=bytes(ctx_data), is_writable=True),
            Acct(k_extra, pid, data=bytes(16), is_writable=True),
        ]
        cases.append(Case(f"evil:known_atk{mode_atk}", "evil_matcher", bytes(ix), accts))

    # Boundary tests (short ix, 0 accounts, 1 account + mode 7, u64::MAX wraparound on maxQty+1, limitPrice+1, markP*2)
    cases.append(Case("evil:short_ix", "evil_matcher", bytes(79), [Acct(k_ctx, pid, data=bytes(64))]))
    cases.append(Case("evil:no_accts", "evil_matcher", bytes(80), []))
    ctx7 = bytearray(64); ctx7[48] = 7
    cases.append(Case("evil:atk7_1acct", "evil_matcher", bytes(80), [Acct(k_ctx, pid, data=bytes(ctx7))]))

    for atk in [0, 1, 6]:
        for val in [0, 1, 2, (1 << 63) - 1, 1 << 63, (1 << 64) - 2, (1 << 64) - 1]:
            ctx_data = bytearray(64); ctx_data[48] = atk
            ix = bytearray(80)
            struct.pack_into("<Q", ix, 24, val)
            ix[32] = 0 if (val & 1) else 1
            ix[33] = 1 if (val & 2) else 0
            struct.pack_into("<Q", ix, 48, val)
            struct.pack_into("<Q", ix, 56, val)
            struct.pack_into("<Q", ix, 64, val)
            cases.append(Case(f"evil:bnd_atk{atk}_{val}", "evil_matcher", bytes(ix),
                              [Acct(k_ctx, pid, data=bytes(ctx_data))]))

    for i in range(n_rand):
        ctx_data = bytearray(rng.randbytes(rng.choice([49, 64, 272])))
        ctx_data[48] = rng.choice([0, 1, 2, 3, 4, 5, 6, 7, 8, 255])
        ix_len = rng.choice([0, 79, 80, 128])
        ix = bytearray(rng.randbytes(ix_len))
        accts = [Acct(k_ctx, pid, data=bytes(ctx_data), is_writable=True)]
        if rng.random() < 0.7:
            accts.append(Acct(k_extra, pid, data=rng.randbytes(rng.choice([1, 8, 64])), is_writable=True))
        cases.append(Case(f"evil:rand_{i}", "evil_matcher", bytes(ix), accts))
    return cases

def make_matcher_ctx(owner: bytes, half_sp: int, impact: int, max_fill: int,
                     paused: int, allowed: List[int]) -> bytes:
    d = bytearray(272)
    struct.pack_into("<I", d, 0, MAGIC_MRET)
    struct.pack_into("<I", d, 4, 0)
    d[144:176] = owner
    struct.pack_into("<Q", d, 176, half_sp)
    struct.pack_into("<Q", d, 184, impact)
    struct.pack_into("<Q", d, 192, max_fill)
    d[200] = paused
    d[201] = len(allowed)
    for i, mid in enumerate(allowed[:8]):
        struct.pack_into("<Q", d, 208 + i * 8, mid)
    return bytes(d)

def gen_matcher(rng: random.Random, n_rand: int) -> List[Case]:
    cases = []
    pid = PROG_IDS["matcher"]
    k_ctx = det_key("matcher:ctx")
    k_owner = det_key("matcher:owner")

    # Known-good Op 0 InitPropAmm
    ix0 = bytearray(28 + 16)
    ix0[0] = 0; ix0[1] = 0; ix0[2] = 2
    struct.pack_into("<QQQ", ix0, 4, 50, 100, 10_000_000)
    struct.pack_into("<QQ", ix0, 28, 1, 2)
    cases.append(Case("matcher:init_ok", "matcher", bytes(ix0), [
        Acct(k_ctx, pid, is_signer=True, is_writable=True, data=bytes(272)),
        Acct(k_owner, SYS_PROG_ID, is_signer=True, is_writable=False, data=b""),
    ]))

    # Known-good Op 1 UpdatePropAmm
    ctx_init = make_matcher_ctx(k_owner, 50, 100, 10_000_000, 0, [1, 2, 3, 4, 5, 6, 7, 8])
    ix1 = bytearray(28)
    ix1[0] = 1; ix1[1] = 0
    struct.pack_into("<QQQ", ix1, 4, 25, 200, 50_000_000)
    cases.append(Case("matcher:update_ok", "matcher", bytes(ix1), [
        Acct(k_ctx, pid, is_signer=False, is_writable=True, data=ctx_init),
        Acct(k_owner, SYS_PROG_ID, is_signer=True, is_writable=False, data=b""),
    ]))

    # Known-good Op 2 Quote (k = 1, 2, 4, 8 — exercises scanBatchNotionals, searchDiscount, mulDiv64 slow path!)
    for k in [1, 2, 4, 8]:
        ix2 = bytearray(32 + k * 48)
        ix2[0] = 2; ix2[1] = k
        struct.pack_into("<Q", ix2, 24, 99 + k)
        for j in range(k):
            off = 32 + j * 48
            ix2[off + 0] = [0, 1, 4][j % 3]   # mode
            ix2[off + 1] = j % 2               # side
            ix2[off + 2] = 0                   # rFlags
            struct.pack_into("<Q", ix2, off + 8, (j % 8) + 1)        # mid
            struct.pack_into("<Q", ix2, off + 16, 5_000_000 + j * 1234567)  # maxQty
            struct.pack_into("<Q", ix2, off + 32, 50_000_000 + j * 10_000_000)  # markP
            struct.pack_into("<Q", ix2, off + 40, 500)               # maxMove
        cases.append(Case(f"matcher:quote_ok_k{k}", "matcher", bytes(ix2), [
            Acct(k_ctx, pid, is_writable=True, data=ctx_init),
        ]))

    # Extreme 128-bit Notional / mulDiv64 / searchDiscount boundary tests
    for idx_b, (half_sp, impact, max_fill, qty, mark, max_move) in enumerate([
        (10000, 10000, (1 << 64) - 1, (1 << 64) - 1, MAX_PRICE, 10000),
        (10000, (1 << 64) - 1, (1 << 64) - 1, (1 << 64) - 1, MAX_PRICE, (1 << 64) - 1),
        (9999, 0x100000001, 0x100000001, 0x100000001, MAX_PRICE, 5000),
        (1, 1, 1, 1, 1, 0),
        (0, 0, (1 << 64) - 1, (1 << 63), MAX_PRICE, 10000),
        (5001, 100000, (1 << 62), (1 << 62), MAX_PRICE - 1, 10000),
    ]):
        ctx_b = make_matcher_ctx(k_owner, half_sp, impact, max_fill, 0, [1, 2])
        ix2 = bytearray(32 + 2 * 48)
        ix2[0] = 2; ix2[1] = 2
        struct.pack_into("<Q", ix2, 24, idx_b + 1)
        # Leg 0: buy, Leg 1: sell (triggers searchDiscount!)
        for j, (mode, side, q, m) in enumerate([(0, 1, qty, mark), (0, 0, max(1, qty // 3), max(1, mark // 2))]):
            off = 32 + j * 48
            ix2[off + 0] = mode; ix2[off + 1] = side; ix2[off + 2] = 0
            struct.pack_into("<Q", ix2, off + 8, j + 1)
            struct.pack_into("<Q", ix2, off + 16, q)
            struct.pack_into("<Q", ix2, off + 32, m)
            struct.pack_into("<Q", ix2, off + 40, max_move)
        cases.append(Case(f"matcher:quote_extreme_{idx_b}", "matcher", bytes(ix2), [
            Acct(k_ctx, pid, is_writable=True, data=ctx_b),
        ]))

    # Random fuzzing across Op 0, 1, 2 + invalid ops
    for i in range(n_rand):
        op = rng.choice([0, 1, 2, 2, 2, 2, 3, 255])
        if op == 0:
            n_al = rng.choice([0, 1, 2, 8, 9])
            ix = bytearray(rng.choice([0, 28, 35, 28 + max(1, min(n_al, 8)) * 8]))
            if len(ix) >= 28:
                ix[0] = 0; ix[1] = rng.choice([0, 1, 255]); ix[2] = n_al
                struct.pack_into("<QQQ", ix, 4,
                                 rng.choice(U64_BOUNDARIES),
                                 rng.choice(U64_BOUNDARIES),
                                 rng.choice(U64_BOUNDARIES))
                for j in range(min(n_al, (len(ix) - 28) // 8)):
                    struct.pack_into("<Q", ix, 28 + j * 8, rng.choice([0, 1, 2, (1 << 64) - 1]))
            cases.append(Case(f"matcher:rand_op0_{i}", "matcher", bytes(ix), [
                Acct(k_ctx, pid, is_signer=rng.choice([True, False]), is_writable=True,
                     data=bytes(rng.choice([0, 271, 272]))),
                Acct(k_owner, SYS_PROG_ID, is_signer=rng.choice([True, False]), is_writable=False),
            ]))
        elif op == 1:
            ix = bytearray(rng.choice([1, 27, 28]))
            if len(ix) >= 28:
                ix[0] = 1; ix[1] = rng.choice([0, 1, 2])
                struct.pack_into("<QQQ", ix, 4,
                                 rng.choice(U64_BOUNDARIES),
                                 rng.choice(U64_BOUNDARIES),
                                 rng.choice(U64_BOUNDARIES))
            cases.append(Case(f"matcher:rand_op1_{i}", "matcher", bytes(ix), [
                Acct(k_ctx, pid, is_writable=True, data=ctx_init),
                Acct(k_owner, SYS_PROG_ID, is_signer=True, is_writable=False),
            ]))
        elif op == 2:
            k = rng.choice([0, 1, 2, 3, 5, 8, 9])
            half_sp = rng.choice([0, 1, 50, 5000, 9999, 10000, 10001])
            impact = rng.choice([0, 1, 100, 10000, 0x100000001, (1 << 63), (1 << 64) - 1])
            max_fill = rng.choice([1, 100, 10_000_000, 0x100000001, (1 << 62), (1 << 64) - 1])
            allowed = [1, 2, 3, 4, 5, 6, 7, 8][:rng.randint(1, 8)]
            ctx_r = make_matcher_ctx(k_owner, half_sp, impact, max_fill, rng.choice([0, 0, 0, 1]), allowed)
            ix_len = 32 + max(1, min(k, 8)) * 48
            ix = bytearray(ix_len)
            ix[0] = 2; ix[1] = k
            struct.pack_into("<Q", ix, 24, rng.getrandbits(64))
            for j in range((ix_len - 32) // 48):
                off = 32 + j * 48
                ix[off + 0] = rng.choice([0, 1, 2, 3, 4, 5])
                ix[off + 1] = rng.choice([0, 1, 2, 255])
                ix[off + 2] = rng.choice([0, 0, 0, 1, 2])
                struct.pack_into("<Q", ix, off + 8, rng.choice(allowed + [0, 99]))
                struct.pack_into("<Q", ix, off + 16, rng.choice(U64_BOUNDARIES))
                struct.pack_into("<Q", ix, off + 32, rng.choice([0, 1, 100, 50_000_000, MAX_PRICE - 1, MAX_PRICE, MAX_PRICE + 1]))
                struct.pack_into("<Q", ix, off + 40, rng.choice(U64_BOUNDARIES))
            cases.append(Case(f"matcher:rand_op2_{i}", "matcher", bytes(ix), [
                Acct(k_ctx, pid, is_writable=True, data=ctx_r),
            ]))
        else:
            cases.append(Case(f"matcher:rand_badop_{i}", "matcher", bytes([op]), [
                Acct(k_ctx, pid, is_writable=True, data=ctx_init),
            ]))
    return cases

def make_dex_data(quote_mint: bytes, vault_pda: bytes, next_mid: int = 1, next_pid: int = 1,
                  vault_bal: int = 2_000_000_000, total_cap: int = 2_000_000_000) -> bytes:
    d = bytearray(136)
    struct.pack_into("<I", d, 0, MAGIC_DEX)
    d[4] = 2  # version
    d[5] = 254  # vaultBump
    d[6] = 6  # decimals
    d[7] = 0  # allowFreeze
    d[8:40] = quote_mint
    d[40:72] = vault_pda
    struct.pack_into("<Q", d, 72, next_mid)
    struct.pack_into("<Q", d, 80, next_pid)
    struct.pack_into("<Q", d, 88, vault_bal)
    struct.pack_into("<Q", d, 96, total_cap)
    return bytes(d)

def make_market_data(dex_key: bytes, oracle_auth: bytes, mid: int = 1, mark_price: int = 50_000_000,
                     last_slot: int = 100, max_stale: int = 100, im_bps: int = 1000, mm_bps: int = 500,
                     liq_fee_bps: int = 100, trade_fee_bps: int = 10, max_move_bps: int = 50,
                     max_oi: int = 100_000_000, funding_cfg: int = (100 << 48) | (50 << 32),
                     status: int = 0) -> bytes:
    m = bytearray(464)
    struct.pack_into("<I", m, 0, MAGIC_MARKET)
    m[4] = status
    struct.pack_into("<H", m, 6, 0)  # maxFrontBps
    struct.pack_into("<Q", m, 8, mid)
    m[16:48] = dex_key
    m[48:80] = oracle_auth
    struct.pack_into("<Q", m, 80, mark_price)
    struct.pack_into("<Q", m, 88, last_slot)
    struct.pack_into("<Q", m, 112, max_stale)
    struct.pack_into("<Q", m, 128, im_bps)
    struct.pack_into("<Q", m, 136, mm_bps)
    struct.pack_into("<Q", m, 144, liq_fee_bps)
    struct.pack_into("<Q", m, 152, trade_fee_bps)
    struct.pack_into("<Q", m, 160, max_move_bps)
    struct.pack_into("<Q", m, 168, max_oi)
    struct.pack_into("<Q", m, 240, ADL_ONE)
    struct.pack_into("<Q", m, 248, ADL_ONE)
    struct.pack_into("<Q", m, 256, K_ZERO)
    struct.pack_into("<Q", m, 264, K_ZERO)
    struct.pack_into("<Q", m, 296, 1_000_000)  # minMm
    struct.pack_into("<Q", m, 344, funding_cfg)
    struct.pack_into("<Q", m, 352, PREM_ZERO)
    return bytes(m)

def make_pfl_data(dex_key: bytes, owner_key: bytes, pid_num: int = 1, capital: int = 100_000_000) -> bytes:
    p = bytearray(976)
    struct.pack_into("<I", p, 0, MAGIC_PFL)
    struct.pack_into("<Q", p, 8, pid_num)
    p[24:56] = dex_key
    p[56:88] = owner_key
    struct.pack_into("<Q", p, 88, capital)
    return bytes(p)

def gen_core_cpifree(rng: random.Random, n_rand: int) -> List[Case]:
    cases = []
    pid = PROG_IDS["core"]
    k_dex = det_key("core:dex")
    k_mkt = det_key("core:mkt")
    k_mint = det_key("core:mint")
    k_vault = det_key("core:vault")
    k_orac = det_key("core:orac")
    k_pfl1 = det_key("core:pfl1")
    k_pfl2 = det_key("core:pfl2")
    k_u1 = det_key("core:u1")
    k_u2 = det_key("core:u2")
    k_rew = det_key("core:rew")

    dex_d = make_dex_data(k_mint, k_vault)
    mkt_d = make_market_data(k_dex, k_orac)
    pfl1_d = make_pfl_data(k_dex, k_u1, 1, 500_000_000)
    pfl2_d = make_pfl_data(k_dex, k_u2, 2, 500_000_000)

    # Known-good Op 2 CreateMarket
    ix_cm = bytearray(123)
    ix_cm[0] = 2
    struct.pack_into("<QQQQQQQQQ", ix_cm, 1,
                     50_000_000, 1000, 500, 50, 10, 50, 100_000_000, 0, 100)
    struct.pack_into("<Q", ix_cm, 73, 1_000_000)  # minMm
    ix_cm[81:113] = k_rew
    struct.pack_into("<Q", ix_cm, 113, (100 << 48) | (50 << 32))
    struct.pack_into("<H", ix_cm, 121, 500)  # maxFrontBps
    cases.append(Case("core:create_market_ok", "core", bytes(ix_cm), [
        Acct(k_dex, pid, is_writable=True, data=dex_d),
        Acct(k_mkt, pid, is_writable=True, data=bytes(464)),
        Acct(k_mint, SYS_PROG_ID, is_writable=False),
        Acct(k_orac, SYS_PROG_ID, is_writable=False),
    ], slot=1234))

    # Known-good Op 4 UpdateOracle (loaded market with OI so funding + clamp + applySidePay run!)
    mkt_loaded = bytearray(mkt_d)
    struct.pack_into("<QQQQ", mkt_loaded, 208, 1_000_000, 1_000_000, 1_000_000, 1_000_000)
    ix_uo = bytearray(18)
    ix_uo[0] = 4
    struct.pack_into("<Q", ix_uo, 1, 50_100_000)
    ix_uo[9] = 1
    struct.pack_into("<Q", ix_uo, 10, 100)
    cases.append(Case("core:update_oracle_ok", "core", bytes(ix_uo), [
        Acct(k_mkt, pid, is_writable=True, data=bytes(mkt_loaded)),
        Acct(k_orac, SYS_PROG_ID, is_signer=True, is_writable=False),
    ], slot=105))

    # Known-good Op 5 InitPortfolio
    cases.append(Case("core:init_pfl_ok", "core", bytes([5]), [
        Acct(k_dex, pid, is_writable=True, data=dex_d),
        Acct(k_pfl1, pid, is_writable=True, data=bytes(976)),
        Acct(k_u1, SYS_PROG_ID, is_signer=True, is_writable=False),
    ], slot=105))

    # Known-good Op 11 Trade (mode 0 open long vs short! Account order: dex, mkt, pflL, ownerL, pflS, ownerS)
    ix_tr = bytearray(19)
    ix_tr[0] = 11
    ix_tr[1] = 0  # mode 0 (open)
    struct.pack_into("<Q", ix_tr, 2, 2_000_000)     # qty = 2.0
    struct.pack_into("<Q", ix_tr, 10, 50_000_000)   # execPrice
    ix_tr[18] = 0
    cases.append(Case("core:trade_open_ok", "core", bytes(ix_tr), [
        Acct(k_dex, pid, is_writable=True, data=dex_d),
        Acct(k_mkt, pid, is_writable=True, data=mkt_d),
        Acct(k_pfl1, pid, is_writable=True, data=pfl1_d),
        Acct(k_u1, SYS_PROG_ID, is_signer=True, is_writable=False),
        Acct(k_pfl2, pid, is_writable=True, data=pfl2_d),
        Acct(k_u2, SYS_PROG_ID, is_signer=True, is_writable=False),
    ], slot=105))

    # Known-good Op 23 TradeWithMatcher CPI into Matcher (k=1 and k=2!)
    k_mctx = det_key("core:twm_mctx")
    k_mkt2 = det_key("core:twm_mkt2")
    mkt2_d = make_market_data(k_dex, k_orac, mid=2, mark_price=20_000_000)
    lp_pfl_m = bytearray(pfl2_d)
    lp_pfl_m[112:144] = k_mctx  # PortfolioHeader.matcherCtx @ 112
    mctx_d = make_matcher_ctx(k_u2, 20, 10, 10_000_000, 0, [1, 2])
    for k in [1, 2]:
        ix_twm = bytearray(2 + 18 * k)
        ix_twm[0] = 23; ix_twm[1] = k
        for j in range(k):
            off = 2 + 18 * j
            ix_twm[off + 0] = 0  # mode=open
            ix_twm[off + 1] = 1 if j == 0 else 0  # takerIsLong
            struct.pack_into("<Q", ix_twm, off + 2, 1_000_000)
            struct.pack_into("<Q", ix_twm, off + 10, 55_000_000 if j == 0 else 15_000_000)
        accts_twm = [
            Acct(k_dex, pid, is_writable=True, data=dex_d),
            Acct(k_pfl1, pid, is_writable=True, data=pfl1_d),
            Acct(k_u1, SYS_PROG_ID, is_signer=True, is_writable=False),
            Acct(k_pfl2, pid, is_writable=True, data=bytes(lp_pfl_m)),
            Acct(PROG_IDS["matcher"], SYS_PROG_ID, is_writable=False, is_exec=True),
            Acct(k_mctx, PROG_IDS["matcher"], is_writable=True, data=mctx_d),
            Acct(k_mkt, pid, is_writable=True, data=mkt_d),
        ]
        if k == 2:
            accts_twm.append(Acct(k_mkt2, pid, is_writable=True, data=mkt2_d))
        cases.append(Case(f"core:trade_with_matcher_k{k}", "core", bytes(ix_twm), accts_twm, slot=105))

    # Known-good Op 14 StartWindDown (stale oracle: slot > last_slot + max_stale)
    cases.append(Case("core:start_winddown_ok", "core", bytes([14]), [
        Acct(k_mkt, pid, is_writable=True, data=mkt_d),
    ], slot=300))

    # Random fuzzing of Core Op 2, 4, 11, 14, 16, 17, 22, invalid ops
    for i in range(n_rand):
        kind = rng.choice(["create_market", "update_oracle", "trade", "trade", "winddown", "set_matcher", "badop"])
        if kind == "create_market":
            ix = bytearray(rng.choice([81, 113, 121, 123, 187]))
            ix[0] = 2
            struct.pack_into("<QQQQQQQQQ", ix, 1,
                             rng.choice([0, 1, 50_000_000, MAX_PRICE, MAX_PRICE + 1, (1 << 64) - 1]),
                             rng.choice([0, 100, 1000, 10000, 10001]),
                             rng.choice([0, 50, 500, 999, 1000]),
                             rng.choice([0, 10, 50, 500, 501]),
                             rng.choice([0, 10, 1000, 1001]),
                             rng.choice([0, 1, 50, 1500, 1501]),
                             rng.choice([0, 1, 100_000_000, (1 << 64) - 1]),
                             0,
                             rng.choice([0, 1, 100, 9000, 9001]))
            struct.pack_into("<Q", ix, 73, rng.choice([0, 1, 1_000_000, (1 << 64) - 1]))
            if len(ix) >= 113:
                ix[81:113] = k_rew
            if len(ix) >= 121:
                struct.pack_into("<Q", ix, 113, rng.choice([0, (100 << 48) | (50 << 32), (0xFFFF << 48) | (500 << 32), (1 << 64) - 1]))
            if len(ix) >= 123:
                struct.pack_into("<H", ix, 121, rng.choice([0, 1, 500, 10000, 10001, 65535]))
            cases.append(Case(f"core:rand_cm_{i}", "core", bytes(ix), [
                Acct(k_dex, pid, is_writable=True, data=dex_d),
                Acct(k_mkt, pid, is_writable=True, data=bytes(464)),
                Acct(k_mint, SYS_PROG_ID, is_writable=False),
                Acct(k_orac, SYS_PROG_ID, is_writable=False),
            ], slot=rng.choice([0, 1, 100, (1 << 63), (1 << 64) - 1])))
        elif kind == "update_oracle":
            ix = bytearray(18)
            ix[0] = 4
            struct.pack_into("<Q", ix, 1, rng.choice([0, 1, 49_800_000, 50_000_000, 50_200_000, MAX_PRICE, (1 << 64) - 1]))
            ix[9] = rng.choice([0, 1, 2, 255])
            struct.pack_into("<Q", ix, 10, rng.choice([0, 1, 1000, 50000, (1 << 63), (1 << 64) - 1]))
            m_var = bytearray(mkt_d)
            # Sometimes set nonzero OI so market is non-empty!
            if rng.random() < 0.6:
                oi = rng.choice([1, 1_000_000, 100_000_000])
                struct.pack_into("<QQ", m_var, 208, oi, oi)
                struct.pack_into("<QQ", m_var, 224, oi, oi)
            last_sl = rng.choice([0, 100, 104, (1 << 64) - 1])
            struct.pack_into("<Q", m_var, 88, last_sl)
            cur_sl = rng.choice([0, 100, 101, 105, 200, (1 << 64) - 1])
            cases.append(Case(f"core:rand_uo_{i}", "core", bytes(ix), [
                Acct(k_mkt, pid, is_writable=True, data=bytes(m_var)),
                Acct(k_orac, SYS_PROG_ID, is_signer=True, is_writable=False),
            ], slot=cur_sl))
        elif kind == "trade":
            ix = bytearray(19)
            ix[0] = 11
            ix[1] = rng.choice([0, 1, 2, 3, 4, 5])
            struct.pack_into("<Q", ix, 2, rng.choice([0, 1, 1000, 2_000_000, 100_000_000, (1 << 64) - 1]))
            struct.pack_into("<Q", ix, 10, rng.choice([0, 1, 49_900_000, 50_000_000, 50_100_000, MAX_PRICE, (1 << 64) - 1]))
            ix[18] = rng.choice([0, 1])
            cap1 = rng.choice([0, 1, 1_000_000, 500_000_000, (1 << 60)])
            cap2 = rng.choice([0, 1, 1_000_000, 500_000_000, (1 << 60)])
            cases.append(Case(f"core:rand_tr_{i}", "core", bytes(ix), [
                Acct(k_dex, pid, is_writable=True, data=dex_d),
                Acct(k_mkt, pid, is_writable=True, data=mkt_d),
                Acct(k_pfl1, pid, is_writable=True, data=make_pfl_data(k_dex, k_u1, 1, cap1)),
                Acct(k_u1, SYS_PROG_ID, is_signer=True, is_writable=False),
                Acct(k_pfl2, pid, is_writable=True, data=make_pfl_data(k_dex, k_u2, 2, cap2)),
                Acct(k_u2, SYS_PROG_ID, is_signer=True, is_writable=False),
            ], slot=rng.choice([100, 105, 200, 201])))
        elif kind == "winddown":
            cases.append(Case(f"core:rand_wd_{i}", "core", bytes([14]), [
                Acct(k_mkt, pid, is_writable=True, data=mkt_d),
            ], slot=rng.choice([0, 99, 100, 200, 201, (1 << 64) - 1])))
        elif kind == "set_matcher":
            cases.append(Case(f"core:rand_sm_{i}", "core", bytes([22]), [
                Acct(k_pfl1, pid, is_writable=True, data=pfl1_d),
                Acct(k_u1, SYS_PROG_ID, is_signer=True, is_writable=False),
                Acct(PROG_IDS["matcher"], SYS_PROG_ID, is_writable=False, is_exec=True),
                Acct(det_key("matcher:ctx"), PROG_IDS["matcher"], is_writable=False, data=bytes(272)),
            ], slot=105))
        else:
            op = rng.choice([1, 3, 15, 18, 20, 26, 255])
            cases.append(Case(f"core:rand_badop_{i}", "core", bytes([op]), [
                Acct(k_mkt, pid, is_writable=True, data=mkt_d),
            ], slot=105))
    return cases

def gen_oracle_adapter(rng: random.Random, n_rand: int) -> List[Case]:
    cases = []
    pid = PROG_IDS["oracle_adapter"]
    core_pid = PROG_IDS["core"]
    k_adp = det_key("oadp:adp")
    k_admin = det_key("oadp:admin")
    k_mkt = det_key("oadp:mkt")
    k_feed = det_key("oadp:feed")
    k_qfeed = det_key("oadp:qfeed")
    k_fowner = det_key("oadp:fowner")
    k_dex = det_key("oadp:dex")
    k_orac = det_key("oadp:orac")

    mkt_d = make_market_data(k_dex, k_orac)

    # Known-good Op 0 InitAdapter (Custom feed, single-leg, 312B and 328B hybrid)
    ix0 = bytearray(28)
    ix0[0] = 0; ix0[1] = 250; ix0[2] = 0; ix0[3] = 0
    struct.pack_into("<QQQ", ix0, 4, 100, 500, 50)
    cases.append(Case("oadp:init_custom_ok", "oracle_adapter", bytes(ix0), [
        Acct(k_adp, pid, is_signer=True, is_writable=True, data=bytes(312)),
        Acct(k_admin, SYS_PROG_ID, is_signer=False, is_writable=False),
        Acct(core_pid, SYS_PROG_ID, is_writable=False, is_exec=True),
        Acct(k_mkt, core_pid, is_writable=False, data=mkt_d),
        Acct(k_feed, k_fowner, is_writable=False, data=bytes(32)),
    ]))

    # Known-good Op 0 InitAdapter with Hybrid AH + EWMA + Quote feed (ix.len = 117, adp = 328B)
    ix0h = bytearray(117)
    ix0h[0] = 0; ix0h[1] = 250; ix0h[2] = 1; ix0h[3] = 2
    struct.pack_into("<QQQ", ix0h, 4, 100, 500, 50)
    ix0h[28:60] = det_key("pyth:fid")
    ix0h[60:92] = det_key("pyth:qfid")
    ix0h[92] = 1  # hybridAh
    struct.pack_into("<QQQ", ix0h, 93, 2000, 500, 50_000_000)
    cases.append(Case("oadp:init_hybrid_ok", "oracle_adapter", bytes(ix0h), [
        Acct(k_adp, pid, is_signer=True, is_writable=True, data=bytes(328)),
        Acct(k_admin, SYS_PROG_ID, is_writable=False),
        Acct(core_pid, SYS_PROG_ID, is_writable=False, is_exec=True),
        Acct(k_mkt, core_pid, is_writable=False, data=mkt_d),
        Acct(k_feed, k_fowner, is_writable=False, data=bytes(140)),
        Acct(k_qfeed, k_fowner, is_writable=False, data=bytes(256)),
    ]))

    # Random fuzzing of Op 0 InitAdapter across lengths, feedTypes, flags, hybrid params
    for i in range(n_rand):
        ix_len = rng.choice([0, 27, 28, 59, 60, 91, 92, 116, 117, 128])
        ix = bytearray(ix_len)
        if ix_len >= 1:
            ix[0] = rng.choice([0, 0, 0, 2, 3, 4, 255])
        if ix_len >= 28:
            ix[1] = rng.randint(0, 255)
            ix[2] = rng.choice([0, 1, 2, 3, 4, 255])
            ix[3] = rng.choice([0, 1, 2, 3, 4, 255])
            struct.pack_into("<QQQ", ix, 4,
                             rng.choice([0, 1, 100, 9000, 9001, (1 << 64) - 1]),
                             rng.choice([0, 500, 10000, 10001]),
                             rng.choice([0, 50, 10000, 10001]))
        if ix_len >= 60 and rng.random() < 0.7:
            ix[28:60] = det_key(f"fid:{i}")
        if ix_len >= 117:
            ix[92] = rng.choice([0, 1, 2])
            struct.pack_into("<QQQ", ix, 93,
                             rng.choice([0, 1, 2000, 10000, 10001]),
                             rng.choice([0, 1, 500, 10000, 10001]),
                             rng.choice([0, 1, 50_000_000, MAX_PRICE, MAX_PRICE + 1]))
        adp_sz = rng.choice([312, 328, 304])
        accts = [
            Acct(k_adp, pid, is_signer=True, is_writable=True, data=bytes(adp_sz)),
            Acct(k_admin, SYS_PROG_ID, is_writable=False),
            Acct(core_pid, SYS_PROG_ID, is_writable=False, is_exec=True),
            Acct(k_mkt, core_pid, is_writable=False, data=mkt_d),
            Acct(k_feed, k_fowner, is_writable=False, data=bytes(32)),
        ]
        if rng.random() < 0.5:
            accts.append(Acct(k_qfeed, k_fowner, is_writable=False, data=bytes(32)))
        cases.append(Case(f"oadp:rand_{i}", "oracle_adapter", bytes(ix), accts))
    return cases

def gen_limit_matcher(rng: random.Random, n_rand: int) -> List[Case]:
    cases = []
    pid = PROG_IDS["limit_matcher"]
    core_pid = PROG_IDS["core"]
    k_book = det_key("lm:book")
    k_owner = det_key("lm:owner")
    k_dex = det_key("lm:dex")

    # Known-good Op 0 InitLimitBook
    cases.append(Case("lm:init_ok", "limit_matcher", bytes([0]), [
        Acct(k_book, pid, is_signer=True, is_writable=True, data=bytes(896)),
        Acct(k_owner, SYS_PROG_ID, is_signer=True, is_writable=False),
        Acct(core_pid, SYS_PROG_ID, is_writable=False, is_exec=True),
        Acct(k_dex, core_pid, is_writable=False, data=make_dex_data(det_key("lm:m"), det_key("lm:v"))),
    ]))

    # Build an initialized LimitBook
    book_d = bytearray(896)
    struct.pack_into("<I", book_d, 0, MAGIC_MRET)
    book_d[144:176] = k_owner
    book_d[176:208] = core_pid
    book_d[208:240] = k_dex

    # Known-good Op 1 PlaceOrder across all 5 order types (0..4) — 54 bytes:
    # [1, slotIdx, orderType, makerIsBuy, flags, ocoLink, marketId@6, limitPrice@14, trigPrice@22, remQty@30, expirySlot@38, paramA@46]
    for otype in range(5):
        ix = bytearray(54)
        ix[0] = 1
        ix[1] = otype       # slot
        ix[2] = otype       # orderType
        ix[3] = otype % 2   # makerIsBuy
        ix[4] = 0           # flags
        ix[5] = 0xFF        # ocoLink
        struct.pack_into("<Q", ix, 6, 1)               # marketId
        struct.pack_into("<Q", ix, 14, 50_000_000)     # limitPrice
        struct.pack_into("<Q", ix, 22, 49_000_000 if otype != 4 else 500_000)  # triggerPrice/sliceQty
        struct.pack_into("<Q", ix, 30, 2_000_000)      # remainingQty
        struct.pack_into("<Q", ix, 38, 0)              # expirySlot
        struct.pack_into("<Q", ix, 46, 100 if otype in (3, 4) else 50)  # paramA
        cases.append(Case(f"lm:place_otype{otype}", "limit_matcher", bytes(ix), [
            Acct(k_book, pid, is_writable=True, data=bytes(book_d)),
            Acct(k_owner, SYS_PROG_ID, is_signer=True, is_writable=False),
        ], slot=100))

    for i in range(n_rand):
        op = rng.choice([0, 1, 1, 1, 3, 4, 255])
        if op == 1:
            ix = bytearray(rng.choice([53, 54]))
            if len(ix) >= 54:
                ix[0] = 1
                ix[1] = rng.choice([0, 1, 7, 8, 255])
                ix[2] = rng.choice([0, 1, 2, 3, 4, 5])
                ix[3] = rng.choice([0, 1, 2])
                ix[4] = rng.choice([0, 1, 2, 4, 8, 16, 31, 32, 63, 255])
                ix[5] = rng.choice([0, 1, 7, 8, 0xFF])
                struct.pack_into("<QQQQQQ", ix, 6,
                                 rng.choice([0, 1, 2]),
                                 rng.choice([0, 1, 50_000_000, MAX_PRICE, MAX_PRICE + 1]),
                                 rng.choice([0, 1, 49_000_000, MAX_PRICE, MAX_PRICE + 1]),
                                 rng.choice([0, 1, 1_000_000, (1 << 64) - 1]),
                                 rng.choice([0, 50, 100, 101, (1 << 64) - 1]),
                                 rng.choice([0, 1, 100, 5000, 10000, 10001, (1 << 64) - 1]))
            cases.append(Case(f"lm:rand_place_{i}", "limit_matcher", bytes(ix), [
                Acct(k_book, pid, is_writable=True, data=bytes(book_d)),
                Acct(k_owner, SYS_PROG_ID, is_signer=True, is_writable=False),
            ], slot=100))
        elif op == 3:
            cases.append(Case(f"lm:rand_cancel_{i}", "limit_matcher", bytes([3, rng.choice([0, 7, 8])]), [
                Acct(k_book, pid, is_writable=True, data=bytes(book_d)),
                Acct(k_owner, SYS_PROG_ID, is_signer=True, is_writable=False),
            ]))
        elif op == 4:
            cases.append(Case(f"lm:rand_pause_{i}", "limit_matcher", bytes([4, rng.choice([0, 1, 2])]), [
                Acct(k_book, pid, is_writable=True, data=bytes(book_d)),
                Acct(k_owner, SYS_PROG_ID, is_signer=True, is_writable=False),
            ]))
        else:
            cases.append(Case(f"lm:rand_op{op}_{i}", "limit_matcher", bytes([op]), [
                Acct(k_book, pid, is_writable=True, data=bytes(book_d)),
                Acct(k_owner, SYS_PROG_ID, is_signer=True, is_writable=False),
            ]))
    return cases

def gen_gov(rng: random.Random, n_rand: int) -> List[Case]:
    cases = []
    pid = PROG_IDS["governance_module"]
    k_realm = det_key("gov:realm")
    k_prop = det_key("gov:prop")
    k_esc = det_key("gov:esc")
    k_rec = det_key("gov:rec")
    k_voter = det_key("gov:voter")
    k_mint = det_key("gov:mint")
    k_vault = det_key("gov:vault")
    k_tgt = det_key("gov:tgt")
    k_rcpt = det_key("gov:rcpt")

    realm_d = bytearray(88)
    struct.pack_into("<I", realm_d, 0, MAGIC_GOV_REALM)
    realm_d[4] = 1
    realm_d[5] = 250
    realm_d[8:40] = k_mint
    struct.pack_into("<Q", realm_d, 40, 1000)  # votingPeriodSlots
    struct.pack_into("<Q", realm_d, 48, 1)     # nextProposalId
    realm_d[56:88] = k_vault

    # SPL Mint (82 bytes): supply at offset 36 (u64), decimals at 44, is_initialized at 45
    mint_d = bytearray(82)
    struct.pack_into("<Q", mint_d, 36, 1_000_000)
    mint_d[44] = 6
    mint_d[45] = 1
    tok_prog = bytes.fromhex("06ddf6e1d765a193d9cbe146ceeb79ac1cb485ed5f5b37913a8cf5857eff00a9")  # Tokenkeg...

    # Op 3 CreateProposal: [3, actionKind:u8, targetKind:u8, newValue:u64, targetKey:32, receiptProgram:32] (75B)
    ix3 = bytearray(75)
    ix3[0] = 3; ix3[1] = 0; ix3[2] = 0
    struct.pack_into("<Q", ix3, 3, 5000)
    ix3[11:43] = k_tgt
    ix3[43:75] = k_rcpt
    cases.append(Case("gov:create_prop_ok", "governance_module", bytes(ix3), [
        Acct(k_realm, pid, is_writable=True, data=bytes(realm_d)),
        Acct(k_prop, pid, is_signer=True, is_writable=True, data=bytes(144)),
        Acct(k_mint, tok_prog, is_writable=False, data=bytes(mint_d)),
    ], slot=100))

    # Op 5 FinalizeProposal: Accounts [prop (W), realm, mint]
    prop_d = bytearray(144)
    struct.pack_into("<I", prop_d, 0, MAGIC_GOV_PROP)
    prop_d[4] = 0  # open
    prop_d[8:40] = k_realm
    struct.pack_into("<Q", prop_d, 40, 1)
    struct.pack_into("<Q", prop_d, 120, 1100)       # votingEndSlot
    struct.pack_into("<Q", prop_d, 128, 1_000_000)  # snapshotSupply
    struct.pack_into("<Q", prop_d, 136, 500_001)    # yesVotes > 50%
    cases.append(Case("gov:finalize_ok", "governance_module", bytes([5]), [
        Acct(k_prop, pid, is_writable=True, data=bytes(prop_d)),
        Acct(k_realm, pid, is_writable=False, data=bytes(realm_d)),
        Acct(k_mint, tok_prog, is_writable=False, data=bytes(mint_d)),
    ], slot=1200))

    for i in range(n_rand):
        op = rng.choice([3, 5, 5, 11, 255])
        if op == 3:
            ix = bytearray(75)
            ix[0] = 3
            ix[1] = rng.choice([0, 1, 2, 3, 4])
            ix[2] = rng.choice([0, 1, 2])
            struct.pack_into("<Q", ix, 3, rng.choice(U64_BOUNDARIES))
            ix[11:43] = k_tgt
            ix[43:75] = k_rcpt
            m_var = bytearray(mint_d)
            struct.pack_into("<Q", m_var, 36, rng.choice([0, 1, 1_000_000, (1 << 64) - 1]))
            cases.append(Case(f"gov:rand_op3_{i}", "governance_module", bytes(ix), [
                Acct(k_realm, pid, is_writable=True, data=bytes(realm_d)),
                Acct(k_prop, pid, is_signer=True, is_writable=True, data=bytes(144)),
                Acct(k_mint, tok_prog, is_writable=False, data=bytes(m_var)),
            ], slot=rng.choice([0, 100, (1 << 64) - 500, (1 << 64) - 1])))
        elif op == 5:
            p_var = bytearray(prop_d)
            p_var[4] = rng.choice([0, 1, 2])
            sup = rng.choice([0, 1, 2, 100, 1_000_000, (1 << 63), (1 << 64) - 1])
            yes = rng.choice([0, sup // 2, min((1 << 64) - 1, sup // 2 + 1), sup, (1 << 64) - 1])
            struct.pack_into("<Q", p_var, 128, sup)
            struct.pack_into("<Q", p_var, 136, yes)
            cases.append(Case(f"gov:rand_op5_{i}", "governance_module", bytes([5]), [
                Acct(k_prop, pid, is_writable=True, data=bytes(p_var)),
                Acct(k_realm, pid, is_writable=False, data=bytes(realm_d)),
                Acct(k_mint, tok_prog, is_writable=False, data=bytes(mint_d)),
            ], slot=rng.choice([0, 1099, 1100, 1101, 2000, 2100, 2101, (1 << 64) - 1])))
        else:
            cases.append(Case(f"gov:rand_bad_{i}", "governance_module", bytes([op]), [
                Acct(k_realm, pid, is_writable=False, data=bytes(realm_d)),
            ], slot=100))
    return cases

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lean-bin", required=True)
    ap.add_argument("--rust-bin", required=True)
    ap.add_argument("--build-dir", required=True)
    ap.add_argument("--progs", nargs="+", default=["evil_matcher", "matcher", "limit_matcher", "oracle_adapter", "governance_module", "core"])
    ap.add_argument("--n-rand", type=int, default=100)
    ap.add_argument("--seed", type=int, default=42)
    ap.add_argument("--out-div", default="logs/divergences_raw.jsonl")
    args = ap.parse_args()

    import fuzz_extra as fe
    rng = random.Random(args.seed)
    all_cases: List[Case] = []
    if "evil_matcher" in args.progs:
        all_cases.extend(gen_evil_matcher(rng, args.n_rand))
    if "matcher" in args.progs:
        all_cases.extend(gen_matcher(rng, args.n_rand))
    if "limit_matcher" in args.progs:
        all_cases.extend(gen_limit_matcher(rng, args.n_rand))
    if "oracle_adapter" in args.progs:
        all_cases.extend(gen_oracle_adapter(rng, args.n_rand))
        if "core" in args.progs:
            all_cases.extend(fe.gen_oracle_adapter_crank(rng, min(args.n_rand, 25)))
    if "ewma_oracle" in args.progs:
        all_cases.extend(fe.gen_ewma_oracle(rng, args.n_rand))
    if "governance_module" in args.progs:
        all_cases.extend(gen_gov(rng, args.n_rand))
    if "core" in args.progs:
        all_cases.extend(gen_core_cpifree(rng, args.n_rand))

    print(f"[diff_fuzz] Launching runners for progs={args.progs}, total_cases={len(all_cases)}", flush=True)
    runner = DualRunner(args.lean_bin, args.rust_bin, args.build_dir, args.progs)

    t0 = time.time()
    counts: Dict[str, Dict[str, int]] = {}
    divs = 0
    try:
        with open(args.out_div, "a") as fout:
            for idx, c in enumerate(all_cases):
                st_rec = counts.setdefault(c.prog, {"total": 0, "ok": 0, "err": 0, "div": 0})
                l_st, r_st, diff = runner.run_case(c)
                st_rec["total"] += 1
                if diff is not None:
                    st_rec["div"] += 1
                    divs += 1
                    rec = {"label": c.label, "prog": c.prog, "lean": l_st, "elf": r_st, "diff": diff, "wire": c.to_wire()}
                    fout.write(json.dumps(rec) + "\n")
                    fout.flush()
                    if divs <= 20:
                        print(f"  [DIVERGENCE #{divs}] {c.label}: {diff}", flush=True)
                else:
                    if l_st == "OK":
                        st_rec["ok"] += 1
                    else:
                        st_rec["err"] += 1
    finally:
        runner.close()

    dt = time.time() - t0
    print(f"\n[diff_fuzz] Done in {dt:.2f}s. Summary:")
    for p, rec in counts.items():
        print(f"  {p:20s}: total={rec['total']:5d}  ok={rec['ok']:4d}  err={rec['err']:4d}  div={rec['div']:4d}")
    print(f"Total divergences: {divs}")

if __name__ == "__main__":
    main()
