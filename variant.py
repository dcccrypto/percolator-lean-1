# variant.py SRC inline|branchless [--proofs]: change NewPrice.choose (and, with --proofs, the two proof files).
import sys, pathlib, re
src, kind = pathlib.Path(sys.argv[1]), sys.argv[2]
def sub(path, old, new):
    p = src / path
    s = p.read_text()
    assert s.count(old) >= 1, (path, old)
    p.write_text(s.replace(old, new))
F = "Percolator/Core/Impl/NewPrice.lean"
OLD = "/-- A choice as a call: several choices on one condition do not certify inline. -/\n@[noinline] def choose (c : Bool) (a b : UInt64) : UInt64 := if c then a else b\n"
if kind == "inline":
    sub(F, OLD, "@[inline] def choose (c : Bool) (a b : UInt64) : UInt64 := if c then a else b\n")
else:
    sub(F, OLD, """/-- `if c then a else b` without a jump: several choices on one condition do not certify inline. -/
@[inline] def choose (c : Bool) (a b : UInt64) : UInt64 := b ^^^ ((a ^^^ b) &&& (0 - c.toUInt64))

theorem choose_def (c : Bool) (a b : UInt64) : choose c a b = if c then a else b := by
  cases c
  · have h : (0 - false.toUInt64 : UInt64) = 0 := by decide
    simp [choose, h]
  · have h : (0 - true.toUInt64 : UInt64) = -1 := by decide
    simp only [choose, h, UInt64.and_neg_one, ite_true]
    rw [UInt64.xor_comm a b, ← UInt64.xor_assoc, UInt64.xor_self, UInt64.zero_xor]
""")
    if "--proofs" in sys.argv:
        for f in ("Percolator/Core/Proofs/PriceSide.lean", "Percolator/Core/Proofs/PriceMove.lean"):
            p = src / f
            s = p.read_text()
            s = s.replace("unfold amountWord Impl.NewPrice.choose", "unfold amountWord; simp only [Impl.NewPrice.choose_def]")
            s = re.sub(r"unfold Impl\.NewPrice\.choose ([A-Za-z_][\w.]*)$", r"unfold \1; simp only [Impl.NewPrice.choose_def]", s, flags=re.M)
            s = re.sub(r"unfold Impl\.NewPrice\.choose$", "simp only [Impl.NewPrice.choose_def]", s, flags=re.M)
            assert "unfold Impl.NewPrice.choose" not in s, f
            s = re.sub(r"(simp only \[[^\]]*?)Impl\.NewPrice\.choose\b(?!_)", r"\1Impl.NewPrice.choose_def", s)
            p.write_text(s)
