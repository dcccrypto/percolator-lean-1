#!/usr/bin/env python3
"""Minimal repro: InsuranceModule with ZERO accounts and one op byte + 8 data bytes. Deployed ELF vs AnTT `perc.Ins.Module.dispatch`.
Run: python3 -I ins_zero_accounts.py   (needs ../../harness, build-tree, percolator-lean-f216/build/insurance_module.so)"""
import sys, os
H = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "harness")
sys.path.insert(0, H)
import dt
from dt import *
ops = [1, 2, 3, 4, 5, 6, 255]
cases = [Case("ins-op%d-n0" % op, "insurance_module", bytes([op]) + b"\0" * 8, [], slot=100) for op in ops]
ag = Agave(); ra = [ag.run(c) for c in cases]; ag.close()
ta = antt_eval(cases, lambda c: "dispatch initFail coreNop IX DB", mod="ReproZero")
f = lambda r: ("OK" if r[0] == "OK" else str(r[1]) if isinstance(r[1], str) else "code %#x" % r[1])
for op, r, t in zip(ops, ra, ta):
    print("op %3d  zero accounts: ELF %-32s AnTT code %#x" % (op, f(r), t[0][0]))
