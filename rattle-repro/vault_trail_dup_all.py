#!/usr/bin/env python3
"""Vault Op 9 paying settle with ONE trailing account that duplicates account j (j=0..10), and with two equal trailing accounts.
settle-succeeds-any (VaultLive.antt) excludes only trail accounts equal to accounts 0,1,2.
Run: python3 -I vault_trail_dup_all.py"""
import sys, os
H = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "harness")
sys.path.insert(0, H)
import dt, gen_vault as gv
from dt import *
w = {"vault": key("v"), "rec": key("vr"), "own": key("vo"), "pfl": key("pfl"), "dex": key("vdex"), "mint": key("vmint"),
     "dest": key("vdest"), "dexvault": key("vdexvault"), "tot": 10_000, "sh": 5_000, "pend": 1_000, "delay": 100, "lockup": 0,
     "lastdep": 0, "unlock": 90, "cap": 5_000, "minsh": 0, "totpend": 1_000, "pcap": 1_000_000_000, "plocked": 0,
     "cum": 0, "lastacc": 0, "slot": 100}
base = gv.op_accts(9, w, None)
def case(trailing, label):
    return Case(label, "percolator_vault", bytes([9]), gv.op_accts(9, w, None) + trailing, slot=w["slot"], meta={"op": 9})
cases = [case([Acct(key("trail0"), SYS, data=b"")], "distinct")]
for j in range(len(base)):
    cases.append(case([base[j].clone()], "dup of account %d" % j))
t1 = Acct(key("trail1"), SYS, data=b"")
cases.append(case([t1, t1.clone()], "two equal trailing accounts"))
ag = Agave(); rs = [ag.run(c) for c in cases]; ag.close()
ts = antt_eval(cases, lambda c: gv.HANDLER[9], mod="ReproTrailAll", extra=gv.EXTRA)
fmt = lambda r: "OK" if r[0] == "OK" else "ERR %s" % (r[1] if isinstance(r[1], str) else (r[1] if r[1] < 2**32 else hex(r[1])))
for c, r, t in zip(cases, rs, ts):
    print("%-30s ELF %-12s | AnTT %s" % (c.label, fmt(r), "OK" if t[0][0] == 0 else "err %s" % (t[0][0],)))
