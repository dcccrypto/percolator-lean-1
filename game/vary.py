#!/usr/bin/env python3
# vary.py NAME: one edit of the checkout in the current directory. Each asserts that it finds its place exactly once.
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
V[sys.argv[1]]()
