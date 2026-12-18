#!/usr/bin/env python3
"""Concrete checks of the Gemini-Neon candidate mismatches (Vault, f216be7 ELF vs AnTT model).
Prints ELF result vs AnTT result for each input."""
import sys, os
H = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "harness")
sys.path.insert(0, H)
import dt, gen_vault as gv, struct
from dt import *
w = {"vault": key("v"), "rec": key("vr"), "own": key("vo"), "pfl": key("pfl"), "dex": key("vdex"), "mint": key("vmint"),
     "dest": key("vdest"), "dexvault": key("vdexvault"), "tot": 10_000, "sh": 5_000, "pend": 1_000, "delay": 100, "lockup": 0,
     "lastdep": 0, "unlock": 90, "cap": 5_000, "minsh": 0, "totpend": 1_000, "pcap": 1_000_000_000, "plocked": 0,
     "cum": 0, "lastacc": 0, "slot": 100}
def mk(op, ix, accts=None, label=""):
    a = accts if accts is not None else gv.op_accts(op, w, None)
    return Case(label, "percolator_vault", ix, a, slot=w["slot"], meta={"op": op})
cases = []
# Neon 1a: Op 6 with an empty instruction data and valid accounts (Lean dispatch requires ix.len >= 1)
cases.append((6, mk(6, b"", label="N1a op6 valid 3 accounts, ixd=[]")))
# Neon 1b: 2 accounts, ixd=[]
cases.append((6, mk(6, b"", gv.op_accts(6, w, None)[:2], "N1b op6 2 accounts, ixd=[]")))
# Neon 1c: Op 5 handler fed tag 0 / 99 with an otherwise valid Op 5
_w5 = dict(w); _w5["pend"] = 0; _w5["totpend"] = 0          # a request that would succeed with the right tag
for tag in (5, 0, 99):
    cases.append((5, mk(5, bytes([tag]) + struct.pack("<Q", 1_000), gv.op_accts(5, _w5, None), "N1c op5 valid request, tag byte %d" % tag)))
# Neon 3: Op 9 paying with each CPI-writable account read-only in the outer instruction (3 destTok, 4 dex, 5 vaultPfl, 8 dexVault)
for i, nm in ((3, "destTok"), (4, "dex"), (5, "vaultPfl"), (8, "dexVault")):
    a = gv.op_accts(9, w, None); a[i].writable = False
    cases.append((9, mk(9, bytes([9]), a, "N3 op9 paying, %s read-only in the outer ix" % nm)))
# control: Op 9 paying, everything as in the real call
cases.append((9, mk(9, bytes([9]), None, "control op9 paying")))
# Neon 3b: unused bump / wrong authority PDA (documented: PDA derivation not modeled)
a = gv.op_accts(9, w, None); a[6] = Acct(key("not-the-pda"), SYS)
cases.append((9, mk(9, bytes([9]), a, "N3b op9 paying, vaultAuthPda is not the PDA")))
ag = Agave(); res = [ag.run(c) for _, c in cases]; ag.close()
out = {}
for op in (5, 6, 9):
    idx = [i for i, (o, c) in enumerate(cases) if o == op]
    r = antt_eval([cases[i][1] for i in idx], lambda c, op=op: gv.HANDLER[op], mod="Neon%d" % op, extra=gv.EXTRA)
    for i, t in zip(idx, r): out[i] = t
f = lambda r: "OK" if r[0] == "OK" else str(r[1]) if isinstance(r[1], str) else "code %#x (%d)" % (r[1], r[1] if r[1] < 2**32 else r[1] >> 32)
for i, (op, c) in enumerate(cases):
    t = out[i][0][0]
    print("%-58s ELF %-34s AnTT %s" % (c.label, f(res[i]), "OK" if t == 0 else "code %#x" % t))
