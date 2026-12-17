#!/usr/bin/env python3
"""Model-side (Lean diff-model) + Agave-side (diff_runner) run of the D2 market close->re-create trace.
Usage: python3 -u d2_model_market.py <percolator-lean repo root>   (needs diff-model + diff_runner built, see ../README.md)"""
import os, struct, subprocess, sys
ROOT = os.path.abspath(sys.argv[1])
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "harness"))
import diff_fuzz as df
core = df.PROG_IDS["core"]
BIN = ROOT
pm = subprocess.Popen([f"{BIN}/.lake/build/bin/diff-model"], cwd=BIN, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1)
pr = subprocess.Popen([f"{BIN}/svm-runner/target/release/diff_runner", "--prog", f"core={core.hex()}={BIN}/build/percolator.so"],
                      stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1, cwd=BIN)
def run2(c):
    w = c.to_wire() + "\n"
    pm.stdin.write(w); pm.stdin.flush(); pr.stdin.write(w); pr.stdin.flush()
    return df.parse_resp(pm.stdout.readline().strip()), df.parse_resp(pr.stdout.readline().strip())
k_dex, k_mkt, k_mint, k_orac, k_u = (df.det_key(s) for s in ("v:dex","v:mkt","v:mint","v:orac","v:u"))
dex_d = df.make_dex_data(k_mint, df.det_key("v:vault"), 5, 1, 0, 0)
# drained RESOLVED market (status=2), no OI / legs / balances
mk = bytearray(df.make_market_data(k_dex, k_orac, mid=1, status=2))
c_close = df.Case("close_resolved_mkt", "core", bytes([19]), [
    df.Acct(k_mkt, core, lamports=5_000_000, is_writable=True, data=bytes(mk)),
    df.Acct(k_u, df.SYS_PROG_ID, is_signer=True, is_writable=False),
    df.Acct(df.det_key("v:dest"), df.SYS_PROG_ID, lamports=1_000_000, is_writable=True)], slot=100)
(sm, am), (sr, ar) = run2(c_close)
print(f"Step 1 CloseAccount(RESOLVED market): Lean={sm} | Agave={sr}")
print(f"  Lean  market: lamports={am[0][0]} data_len={len(am[0][1])} magic={am[0][1][:4].hex()}")
print(f"  Agave market: lamports={ar[0][0]} data_len={len(ar[0][1])}")
def cm(im, front):
    ix = bytearray(123); ix[0] = 2
    struct.pack_into("<QQQQQQQQQ", ix, 1, 50_000_000, im, 500, 50, 10, 50, 100_000_000, 0, 100)
    struct.pack_into("<Q", ix, 73, 1_000_000); ix[81:113] = b"\x55"*32
    struct.pack_into("<Q", ix, 113, (100 << 48) | (50 << 32)); struct.pack_into("<H", ix, 121, front)
    return bytes(ix)
# Step 2: same pubkey re-created as 464B core-owned account.
# Lean world still holds its post-close account; Agave world: holder re-allocates a zeroed 464B core-owned account.
c2_lean = df.Case("cm2_lean", "core", cm(2000, 5000), [
    df.Acct(k_dex, core, is_writable=True, data=dex_d),
    df.Acct(k_mkt, core, lamports=am[0][0], is_writable=True, data=am[0][1]),
    df.Acct(k_mint, df.SYS_PROG_ID), df.Acct(k_orac, df.SYS_PROG_ID)], slot=101)
c2_elf = df.Case("cm2_elf", "core", cm(2000, 5000), [
    df.Acct(k_dex, core, is_writable=True, data=dex_d),
    df.Acct(k_mkt, core, lamports=5_000_000, is_writable=True, data=bytes(464)),
    df.Acct(k_mint, df.SYS_PROG_ID), df.Acct(k_orac, df.SYS_PROG_ID)], slot=101)
(sm2, _), _ = run2(c2_lean)
_, (sr2, _) = run2(c2_elf)
print(f"Step 2 CreateMarket on the same pubkey: Lean={sm2} | Agave(after re-allocation)={sr2}")
pm.stdin.close(); pr.stdin.close()
