"""inline.py NAME|none  prints one file: the program's own pure functions (from ../toly), with one break, and the checks."""
import os, re, sys
from mutants import M
R = os.environ.get("TREE", "../toly") + "/"; I = "Percolator/Core/Impl/"
name = sys.argv[1]
def src(f):
    s = open(R + I + f).read()
    if name != "none" and M[name][0] == I + f:
        assert s.count(M[name][1]) == 1; s = s.replace(M[name][1], M[name][2])
    return s
out, imports = [], set()
def add(s):
    for l in re.findall(r"^import (\S+)$", s, re.M):
        if not l.startswith("Percolator.Core.Impl"): imports.add(l)
    out.append("section\n" + re.sub(r"^import .*\n", "", s, flags=re.M) + "\nend\n")
for f in "Settle Funding TradeStep TradeBook TradeMoney TradeSides TradeFill Takeover".split(): add(src(f + ".lean"))
OPEN = """section
namespace Percolator.Core.Impl.%s
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core.Impl
"""
def cut(f, frm, to):
    s = src(f + ".lean"); s = s[s.index(frm):s.index(to)]
    out.append(OPEN % f + s + "\nend Percolator.Core.Impl.%s\nend\n" % f)
cut("NewPrice", "/-- What Op 4 reads. -/", "open Oracle in")
cut("ClearPosition", "/-- What Op 13 reads:", "/-- The position afterwards.")
t = open("Breaks.lean").read(); t = re.sub(r"^import .*\n", "", t, flags=re.M)
imports |= {"LeanSVM.Verify.DslArith", "Percolator.Layout"}
print("\n".join("import " + i for i in sorted(imports)) + "\n" + "\n".join(out) + t)
