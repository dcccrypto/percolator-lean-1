import Percolator.Core.Audit.Cranks
import Percolator.Core.Audit.Funding
import Percolator.Core.Audit.Headline

/-!
# What funding can take from you, however long you wait

`Cranks` says what one price update charges, and `Funding` what a premium adds up to. This page is about a whole
history: any trades, by anybody, any number of price updates at any time, and everything else the program can do.

The two indices of a market say what one coin has won or lost on each side. Take out of them what the mark itself moved,
and funding is all that is left. That is why the sentences compare only the market before with the market after: nothing
has to be added up on the way.

Example: the funding cap is 10 basis points per eight hours and the mark stays at or below $100. Then somebody who is
long one coin for a day (three times eight hours) pays at most 30 cents of funding, and what was owed already when they
came. No trade can push it higher, and no order of price updates can. The program counts slots: here eight hours are
72,000 slots, whatever a clock says.

These sentences are about markets where no side is cut. On a cut side a unit stands for less than a contract, and its
index moves by less.
-/
set_option autoImplicit false

namespace Percolator.Core.Audit.Funding
open LeanSVM LeanSVM.Verify Percolator
open Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline

/-- One step. Whenever the market `k` gets a price, no side of it is cut and its mark until then is at most `most`: an
update charges on the mark before it. -/
def StepBelow (dep : Deployment) (k : Pubkey) (most : Nat) (a : Chain) (e : TxEntry) (b : Chain) : Prop :=
  EntryStep dep a e b ∧ (UpdatesPrice k e → Uncut (marketAt a k) ∧ (marketAt a k).markPrice.toNat ≤ most)

/-- What the index of the longs moved by more than the mark did, from `m` to `n`: their funding for one coin, in index
units. Above 0 they received it. -/
def longsGot (m n : Rec.Market) : Int :=
  ((n.kLong.toNat : Int) - m.kLong.toNat) - ((n.markPrice.toNat : Int) - m.markPrice.toNat) * K_SCALE.toNat
/-- The same for the shorts, who win when the mark falls. -/
def shortsGot (m n : Rec.Market) : Int :=
  ((n.kShort.toNat : Int) - m.kShort.toNat) + ((n.markPrice.toNat : Int) - m.markPrice.toNat) * K_SCALE.toNat

/-- **1. Funding never passes its cap.** From `c` to `c'` anything may happen in the market, as long as no price update
finds a side cut. All funding of a coin together is at most the cap for the slots that passed, and what was owed at the
start, both on the highest mark `most`. No rounding is on top, however many updates there were.
In numbers: `top` is the cap in parts of `PREM_FULL`, and `PREM_FULL * SLOTS_PER_8H` premium-slots are the whole mark.
A fall of an index by `K_SCALE` is one unit of price for each coin. -/
def NeverAboveTheCap : Prop :=
  ∀ (dep : Deployment) (dex k : Pubkey) (c c' : Chain) (es : List TxEntry) (most : Nat),
  Reached Percolator.Core.program dep c → MarketOf c dep.progId dex k →
  let m := marketAt c k; let m' := marketAt c' k
  HistoryPath (StepBelow dep k most) c es c' →
  MarketOf c' dep.progId dex k → m'.marketId = m.marketId → m'.status ≠ STATUS_RESOLVED →
  (longsGot m m').natAbs * (PREM_FULL.toNat * SLOTS_PER_8H.toNat) ≤
    most * ((owedAt m c.slot.toNat).natAbs + top m * (c'.slot.toNat - c.slot.toNat)) * K_SCALE.toNat

/-- **2. What one side pays, the other gets**, to the last index unit, over the same histories. So no funding is lost to
rounding between the two sides of a market, and none is made. (A position that is settled is rounded by itself:
`resultOf`.) -/
def OneSidePaysTheOther : Prop :=
  ∀ (dep : Deployment) (dex k : Pubkey) (c c' : Chain) (es : List TxEntry) (most : Nat),
  Reached Percolator.Core.program dep c → MarketOf c dep.progId dex k →
  let m := marketAt c k; let m' := marketAt c' k
  HistoryPath (StepBelow dep k most) c es c' →
  MarketOf c' dep.progId dex k → m'.marketId = m.marketId → m'.status ≠ STATUS_RESOLVED →
  longsGot m m' + shortsGot m m' = 0

/-- **3. A silent price key costs at most 80 hours**, which are 720,000 slots. Between two price updates, trades may
move the premium as often as anybody likes. What is owed grows by at most the cap for the time that passed, and by no
more than ten times eight hours of it, however long the silence is. Here a side may be cut. -/
def SilenceIsCapped : Prop :=
  ∀ (dep : Deployment) (dex k : Pubkey) (c c' : Chain) (es : List TxEntry),
  Reached Percolator.Core.program dep c → MarketOf c dep.progId dex k →
  let m := marketAt c k; let m' := marketAt c' k
  HistoryPath (EntryStep dep) c es c' → (∀ e ∈ es, ¬ UpdatesPrice k e) →
  MarketOf c' dep.progId dex k → m'.marketId = m.marketId → m'.status ≠ STATUS_RESOLVED →
  (owedAt m' c'.slot.toNat).natAbs ≤ (owedAt m c.slot.toNat).natAbs +
    top m * min (c'.slot.toNat - c.slot.toNat) (SLOTS_PER_8H.toNat * 10)

/-- **4. In one update, the price and the funding together stay in one step.** While anybody holds a position, funding
gets only what the move of the price leaves of the market's step. -/
def OneStepForBoth : Prop := ∀ d : Cranks.Price, Limits d.mkt.before → d.ok → ¬ d.empty →
  d.diff * K_SCALE.toNat + d.funding ≤ d.budget * K_SCALE.toNat

end Percolator.Core.Audit.Funding
