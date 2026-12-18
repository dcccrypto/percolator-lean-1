#!/usr/bin/env python3
"""Minimal repro: PercolatorVault Op 9 (SettleMaturedWithdrawVault), paying settle with ONE trailing account.
 case A: trailing account distinct            -> deployed ELF OK, AnTT model OK   (control)
 case B: trailing account = duplicate of acct0 -> deployed ELF Custom(109) aliasedAccounts, AnTT model OK  (divergence)
Run: python3 -I vault_trail_dup.py   (needs ../../harness, build-tree, percolator-lean-f216/build/{percolator_vault,noop}.so)"""
import sys, os
H = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "harness")
sys.path.insert(0, H)
import dt, gen_vault as gv
from dt import *
w = {"vault": key("v"), "rec": key("vr"), "own": key("vo"), "pfl": key("pfl"), "dex": key("vdex"), "mint": key("vmint"),
     "dest": key("vdest"), "dexvault": key("vdexvault"), "tot": 10_000, "sh": 5_000, "pend": 1_000, "delay": 100, "lockup": 0,
     "lastdep": 0, "unlock": 90, "cap": 5_000, "minsh": 0, "totpend": 1_000, "pcap": 1_000_000_000, "plocked": 0,
     "cum": 0, "lastacc": 0, "slot": 100}
def case(trailing):
    a = gv.op_accts(9, w, None)
    return Case("v-settle", "percolator_vault", bytes([9]), a + trailing, slot=w["slot"], meta={"op": 9})
A = case([Acct(key("trail0"), SYS, data=b"")])
_a0 = gv.op_accts(9, w, None)[0]
B = case([_a0.clone()])
ag = Agave(); ra, rb = ag.run(A), ag.run(B); ag.close()
ta, tb = antt_eval([A, B], lambda c: gv.HANDLER[9], mod="ReproTrail", extra=gv.EXTRA)
fmt = lambda r: "OK" if r[0] == "OK" else "ERR %s" % (r[1] if isinstance(r[1], str) else (r[1] if r[1] < 2**32 else hex(r[1])))
print("A distinct trailing : ELF", fmt(ra), "| AnTT", "OK" if ta[0][0] == 0 else "err %d" % ta[0][0])
print("B duplicate trailing: ELF", fmt(rb), "| AnTT", "OK" if tb[0][0] == 0 else "err %d" % tb[0][0])
