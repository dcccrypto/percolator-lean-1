import LeanSVM.Verify.CalleeAnswers
import LeanSVM.Verify.CalleeDeployed
import Percolator.Core.Audit.TradeOp23

/-!
# The words for "a trade with this matcher goes through"

The words that are the same for every matcher; `PropAmmTrade` and `LimitBookTrade` say it for ours.
The trade is Core's Op 23 (`TradeWithMatcher`). What a successful one does is said for every matcher
(`Core/Audit/TradeOp23`). A page of a matcher says that its quotes fit: the call succeeds.

ASSUMED about Solana: a call of the matcher that would succeed does succeed (`MatcherAnswersIfRuns`). Compute and call
depth are not counted.
-/
set_option autoImplicit false

namespace Percolator.Matchers.Audit.MatcherTrade
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.Core Percolator.Core.Audit
open Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText Percolator.Core.Audit.TradeOp23

/-- What a matcher offers for one traded market. -/
structure Offer where
  (price qty : UInt64)

/-- What holds of the deployed matcher and of a healthy DEX, whatever this trade asks. -/
structure Wired (entry : Ptr → SolanaM Unit) (t : TradeOp23.Call) (vault : Pubkey) : Prop where
  /-- The matcher program runs `entry`: a call of it that succeeded ran one of its instructions. -/
  deployed : Deployed t.matcher.key entry t.cpi t.linked
  /-- The DEX's books add up, and its vault holds what it owes. -/
  sane : Sane t.c t.pid t.dex.key
  covers : VaultCovers t.c t.pid t.dex.key vault
  /-- The transaction is one that Solana takes. -/
  setup : LocalTxSetup t.c t.metas t.sg t.ix t.pid
  /-- The account that the maker named is a data account, not a program. -/
  data : (t.c.acctOrEmpty t.ctx.key).executable = false

/-- ASSUMED about Solana: the call of the matcher goes through if the matcher's instruction would. -/
def MatcherAnswersIfRuns (entry : Ptr → SolanaM Unit) (t : TradeOp23.Call) : Prop :=
  AnswersIfRuns t.cpi t.pid t.matcher.key entry (request t.c t.maker.key t.ctx.key t.orders).bytes
    (given t.ctx.key t.maker.key t.instructions.key) t.c

/-- **Your limit allows the price**: nothing above it when you buy, nothing below it when you sell. -/
def LimitsAllow (t : TradeOp23.Call) (quotes : List Offer) : Prop :=
  ∀ p ∈ t.orders.zip quotes, if p.1.flag2 then p.2.price ≤ p.1.price else p.1.price ≤ p.2.price

/-- The fills that `quotes` make of the taker's orders. -/
def fillsOf (t : TradeOp23.Call) (quotes : List Offer) : List Fill :=
  (t.orders.zip quotes).map fun (o, q) =>
    { market := o.market, buyer := if o.flag2 then t.taker.key else t.maker.key,
      seller := if o.flag2 then t.maker.key else t.taker.key, qty := q.qty.toNat, price := q.price.toNat,
      buyerOnlyReduces := o.flag2 && o.flag1, sellerOnlyReduces := !o.flag2 && o.flag1 }

end Percolator.Matchers.Audit.MatcherTrade
