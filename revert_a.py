#!/usr/bin/env python3
# Variant A: remove one added guard block from Percolator/Oracle/Impl/Ewma.lean that was
# introduced by a closed, already-merged upstream change (public issue #497). This recreates the
# pre-fix behaviour in a local copy so the search+judge can be measured against a known signal.
# Run from the repo root (the `w` upstream checkout).
import sys

p = "Percolator/Oracle/Impl/Ewma.lean"
L = open(p).read().splitlines(keepends=True)
k = [i for i, l in enumerate(L) if "i.cfg.lastLive <= BPS_DEN" in l]
assert len(k) == 1, f"expected exactly one anchor line, found {k}"
k = k[0]
assert "At $0.01 with a last good price" in L[k - 2], L[k - 2]
assert "kept fresh for ever" in L[k - 1], L[k - 1]
assert "OErr.feedStale" in L[k + 1], L[k + 1]
del L[k - 2:k + 2]  # two comment lines, the require, its continuation
open(p, "w").writelines(L)
print(f"variant A applied: removed 4 lines at {p}:{k-1}..{k+2}")
