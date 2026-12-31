# change.py SRC [plant]: NewPrice.choose becomes @[inline]; same number of lines. `plant` swaps its arms (must be refused).
import sys, pathlib
p = pathlib.Path(sys.argv[1]) / "Percolator/Core/Impl/NewPrice.lean"
s = p.read_text()
OLD = "/-- A choice as a call: several choices on one condition do not certify inline. -/\n@[noinline] def choose (c : Bool) (a b : UInt64) : UInt64 := if c then a else b\n"
NEW = "/-- `a` if `c`, else `b`. -/\n@[inline] def choose (c : Bool) (a b : UInt64) : UInt64 := if c then a else b\n"
if len(sys.argv) > 2:
    assert s.count(NEW) == 1
    s = s.replace(NEW, NEW.replace("if c then a else b", "if c then b else a"))
else:
    assert s.count(OLD) == 1
    s = s.replace(OLD, NEW)
p.write_text(s)
