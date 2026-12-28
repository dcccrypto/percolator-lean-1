"""mutants.py NAME TREE  puts one deliberate break into a COPY of the tree."""
import sys, pathlib
I = "Percolator/Core/Impl/"
M = {
 # Strangers
 "s1-fee-rounded-up": (I+"Takeover.lean", "let fee ← bpsFloor value feeBps", "let fee ← bpsCeil value feeBps"),
 "s2-fee-on-all": (I+"Takeover.lean", "let value ← mulDivFloor qty t.mark POS_SCALE", "let value ← mulDivFloor held t.mark POS_SCALE"),
 "s3-loss-stays-open": (I+"Settle.lean", "return (p, { x with cash := x.cash - fromCash, entryK := k,", "return (p, { x with cash := x.cash - fromCash, entryK := if won = 0 then x.entryK else k,"),
 "s4-lock-lost": (I+"ClearPosition.lean", "let capital ← checkedAdd s.capital s.locked", "let capital ← checkedAdd s.capital 0"),
 "s5-unpaid-rest-dropped": (I+"Settle.lean", "{ x with cash, unpaid := x.unpaid - paid })", "{ x with cash, unpaid := if paid = 0 then x.unpaid else 0 })"),
 # Funding ceiling
 "f1-cap-without-step": (I+"Funding.lean", "least ((cfg >>> 32) &&& 0xFFFF) maxMove * 100000000", "greatest ((cfg >>> 32) &&& 0xFFFF) maxMove * 100000000"),
 "f2-charge-rounded-down": (I+"NewPrice.lean", "let charged ← mulDivCeil funding PER_UNIT", "let charged ← mulDivFloor funding PER_UNIT"),
 "f3-charged-twice": (I+"NewPrice.lean", "let rest := amount - charged", "let rest := amount"),
 "f4-shorts-rounded-apart": (I+"NewPrice.lean", "let short ← side (!longsWin) step ", "let short ← side (!longsWin) (step + step / 1000000) "),
 "f5-silence-not-capped": (I+"Funding.lean", "let counted := lastSlot + least (excess slot lastSlot) (SLOTS_PER_8H * 10)", "let counted := greatest lastSlot slot"),
}
if __name__ == "__main__":
    if len(sys.argv) < 3: print("\n".join(M)); sys.exit()
    f, a, b = M[sys.argv[1]]; p = pathlib.Path(sys.argv[2]) / f; s = p.read_text()
    assert s.count(a) == 1, (sys.argv[1], s.count(a)); p.write_text(s.replace(a, b)); print("broke", f)
