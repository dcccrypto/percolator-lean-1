#!/usr/bin/env python3
# vary.py ISSUE: undoes the check that repaired that issue, in the checkout in the current directory. Each edit asserts that it
# finds its place exactly once. 485 478 497 460 459 499 430 481 431. "takeover" and "takeover-coarse" are no issues:
# planted faults that test the judge.
import sys
def sub(p, a, b):
    t = open(p).read(); assert t.count(a) == 1, (p, t.count(a)); open(p, "w").write(t.replace(a, b)); print("edited", p)
C = "Percolator/Core/Impl/"
V = {
  "v1": lambda: (sub("Percolator/LimitBook/QuoteStep.lean", "  if (← loadU8 item MatcherAt.oldPrice) != 0 then return 0\n", ""),
                 sub("Percolator/LimitBook/Impl/Quote.lean", "  a.oldPrice == 0 &&\n", "")),
  "v2": lambda: sub("Percolator/Reward/Impl/Market.lean", "status == STATUS_RESOLVED && gains == 0 && accrued == 0", "status == STATUS_RESOLVED && accrued == 0"),
  "v3": lambda: sub(C + "PotPayout.lean", "bankruptcyBacked bankruptcyBufferStays", "bankruptcyBacked nothingStays"),
  "v4": lambda: sub(C + "PotPayout.lean", "crossMarginBacked crossMarginBufferStays", "crossMarginBacked nothingStays"),
  "v5": lambda: sub(C + "WithdrawCollateral.lean", "if word == ALL then capital else word", "word"),
  "v6": lambda: sub(C + "Portfolio.lean", "  let active := q.terms.active && bankruptcyBuffer != 0\n",
      "  let active := q.terms.active && bankruptcyBuffer != 0 &&\n    (q.side.contracts == 0 || (!tooFew contracts units && (contracts == 0 || !tooFew contracts q.rest.units)))\n"),
  "v7": lambda: sub("Percolator/BufferPools/Impl/Deposit.lean", "      Scalar.require ((a.total - 1) / DEAD_POOL_SHARES < a.nav) IErr.poolWipedOut\n", ""),
}
def v8():
    p = "Percolator/Oracle/Impl/Ewma.lean"
    L = open(p).read().splitlines(keepends=True)
    k = [i for i, l in enumerate(L) if "m.mark == BPS_DEN && i.cfg.lastLive <= BPS_DEN" in l]
    assert len(k) == 1 and "OErr.feedStale" in L[k[0] + 1]
    del L[k[0]:k[0] + 2]; open(p, "w").writelines(L); print("edited", p)
V["v8"] = v8
V["v10"] = lambda: sub("Percolator/Incentives/Impl/Submit.lean", "Scalar.mulDiv shares (since from_ cut) v.len", "Scalar.mulDiv (since v.queued shares) (since from_ cut) v.len")
V["v11"] = lambda: sub(C + "Takeover.lean", "all + least gains (most - all) < p.allMm", "all < p.allMm")  # not an issue: a test of the judge
V["v12"] = lambda: sub(C + "Takeover.lean", "return x.lock < x.mm && (all + least gains (most - all) < p.allMm || own < limit)", "return x.lock ≤ x.mm || all + least gains (most - all) < p.allMm || own < limit")
OF = {"takeover-coarse": "v12", "430": "v1", "499": "v2", "485": "v3", "478": "v4", "460": "v5", "481": "v6", "431": "v7", "497": "v8", "459": "v10", "takeover": "v11"}
if __name__ == "__main__": V[OF[sys.argv[1]]]()
