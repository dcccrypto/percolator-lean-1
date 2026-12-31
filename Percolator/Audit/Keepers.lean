import Percolator.Core.Audit.Cranks
import Percolator.Core.Audit.ClearPosition
import Percolator.Core.Audit.Portfolio
import Percolator.Core.Audit.Resolve
import Percolator.Core.Audit.OwnerOps
import Percolator.Core.Audit.PayIn
import Percolator.Core.Audit.Takeover
import Percolator.Reward.Audit.StartEpoch
import Percolator.Reward.Audit.SettleEpoch
import Percolator.BufferPools.Audit.BufferPoolsInitPool
import Percolator.Oracles.Audit.AdapterRecord
import Percolator.Oracles.Audit.AdapterCrank
import Percolator.Oracles.Audit.EwmaCrank

/-!
# What a keeper can and cannot decide

**A keeper cannot choose who is paid, how much, or where the money goes. A keeper can choose when, and in a market
that cannot pay everybody, who comes first.** The exceptions and the details follow.

A keeper is anybody who sends a call that nobody losing by it has to sign. Core: refresh (10), close a broke (12) or
dead (13) position, wind a market down (14), resolve it (16), pay a resolved gain (17), close it (26), take over (15,
only the taker signs). Also: record and crank a price, start and settle a reward epoch, decide and close a proposal,
apply or veto an incentive proposal, open its pool, move a trailing watermark, ask a PropAMM for a quote, pay into any
account, open a cross-margin buffer pool.

**A. When.** Whoever lands first fixes the moment, also between two of your own transactions.
* If a keeper closes your broke position (12) while the price is down, the position is gone. If nobody calls, it may
  recover. A refresh while the price is down takes the loss from your money and your lock at that moment.
* A takeover can end up impossible because a stranger paid money to you first, or because somebody first refreshed the
  losers of a market in which you are winning.
* When a price is too old, anybody may start a wind-down, and the oracle's price may still arrive. The first of the two
  counts, and a wind-down cannot be undone.
* The same holds elsewhere. The keeper chooses how often a price is cranked, which publications are recorded, at which
  coin supply the votes are counted, what has accrued when an epoch starts, and which price a trailing order sees.

**B. Order, when there is not enough.** A market that cannot pay every gain pays in the order of the refreshes. If
everybody is paid in the end, the order did not matter (`PaidMeansSameResult`), unless a market owes close to 2^64 - 1
units (about 18 trillion USDC), where gains are cut. It happens with two winners and a loser: for one short moment the
market cannot pay the first winner, and everybody is paid at the end (`OrderExample`). A refresh can be refused in one
order and succeed in the other, for example for a hedge. When passed incentive proposals need the same room, the one
that is applied first gets it (#453).

**C. Pay to the keeper.** There are only two kinds. The first is the fee of a takeover: the taker picks whom to take
over, which position and how much, and so also which side of a hedge goes. The second is the rent of a proposal that
failed or was a veto, which goes to whoever closes it.

**D. Rounding.** A refresh rounds against the holder by less than 0.000001 for each position, which is at most about
0.2 USDC a day. For a small position this can be more than its funding. Take 0.1 of a $100 coin and a premium of 0.1%:
the funding of 8 hours is 0.01 USDC. Refreshed after a price in every slot, the payer pays 0.072 and the receiver gets
0. The keeper earns none of it; it stays in the market (#452).
-/
set_option autoImplicit false
namespace Percolator.Audit.Keepers
open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Audit Percolator.Core.Audit.Positions
/-- What these calls ask is asked of the accounts; no condition names the caller (a takeover names the taker). -/
def NobodyIsNamed : Prop :=
  PortfolioText.OnlyTheStateDecides ∧ ClearPosition.OnlyIf ∧ ClearPosition.ItWorks ∧ Cranks.WindDown.Works ∧
  Resolve.ResolveCall.Works ∧ Resolve.ClaimCall.Works ∧ OwnerOps.CloseMkt.Works ∧ TakeoverText.Works ∧ PayIn.Works ∧
  Reward.Audit.SettleEpoch.Works ∧ Reward.Audit.StartEpoch.Works ∧ Oracles.Audit.AdapterRecord.WhoCan ∧
  Oracles.Audit.AdapterCrank.WhoCan ∧ Oracles.Audit.EwmaCrank.WhoCan ∧
  BufferPools.Audit.InitPoolCall.OnlyAndAlwaysIfAllowed
/-- Each of these calls changes only the accounts that it is about. -/
def OnlyTheirAccounts : Prop :=
  PortfolioText.OnlyTheseAccounts ∧ ClearPosition.ClosesOnePosition ∧ Cranks.WindDown.Effect ∧
  Resolve.ResolveCall.Effect ∧ Resolve.ClaimCall.Effect ∧ OwnerOps.CloseMkt.Effect ∧ TakeoverText.OnlyTheseAccounts ∧
  Reward.Audit.SettleEpoch.NothingElseChanges ∧ Reward.Audit.StartEpoch.NothingElseChanges ∧
  Oracles.Audit.AdapterRecord.NothingElse ∧ Oracles.Audit.AdapterCrank.NothingElse ∧
  Oracles.Audit.EwmaCrank.NothingElse ∧ PayIn.GoalGetsIt ∧ BufferPools.Audit.InitPoolCall.PayerPaysTheRent
/-- Refreshes of one dex in a row, from `c` to `c'`, of the portfolios `ps`. Each succeeded: a refused one changes
nothing, so it is not in the list. -/
inductive Refreshes (pid dex : Pubkey) : Chain → List Pubkey → Chain → Prop where
  | none (c) : Refreshes pid dex c [] c
  | next (r : PortfolioText.Call IxOp.refreshLeg) {ps c'} : r.Happened → r.pid = pid → r.dex.key = dex →
      Refreshes pid dex r.after ps c' → Refreshes pid dex r.c (r.portfolio.key :: ps) c'
/-- No gain is left unpaid in an active market. A refresh pays nothing in the others: a market that winds down pays
later by `Claim`, once, at the ratio that `Resolve` fixes. -/
def Paid (c : Chain) (p : Pubkey) : Prop :=
  ∀ l ∈ positions c p, (marketAt c l.market).status = STATUS_ACTIVE → l.posPnl = 0
/-- No gain of these portfolios can be cut: what a market owes, with all that they have won and not booked yet, stays
under 2^64 - 1 units, about 18 trillion USDC. -/
def RoomForGains (c : Chain) (ps : List Pubkey) : Prop := ∀ k qs, qs.Nodup → (∀ q ∈ qs, q ∈ ps) →
  let m := marketAt c k
  (m.totalPosPnl.toNat + heldIn c qs k fun l => if l.side = SIDE_FLAT then 0 else
    l.rawBasis.toNat * ((index m l.side).toNat - l.entryK.toNat) / (POS_SCALE.toNat * K_SCALE.toNat)) ≤ most

/-- From the same chain, two runs of refreshes of the same portfolios, any order and number. If at the end of both none
of these has an unpaid gain, all accounts are the same. `OrderExample` is a case with all of this. -/
def PaidMeansSameResult : Prop := ∀ pid dex c c₁ c₂ ps qs,
  Refreshes pid dex c ps c₁ → Refreshes pid dex c qs c₂ → (∀ p, p ∈ ps ↔ p ∈ qs) → RoomForGains c ps →
  (∀ p ∈ ps, Paid c₁ p ∧ Paid c₂ p) → PortfolioText.SameAccounts c₁ c₂
/-- The sentence above is about something: from one chain, two runs in different orders meet all it asks. Right
after the first refresh of the first run, that portfolio is not paid. -/
def OrderExample : Prop := ∃ pid dex c c₁ c₂ d p ps qs,
  Refreshes pid dex c (p :: ps) c₁ ∧ Refreshes pid dex c qs c₂ ∧ Refreshes pid dex c [p] d ∧ p :: ps ≠ qs ∧
  (∀ x, x ∈ p :: ps ↔ x ∈ qs) ∧ RoomForGains c (p :: ps) ∧ (∀ x ∈ p :: ps, Paid c₁ x ∧ Paid c₂ x) ∧ ¬ Paid d p
/-- After a price, another one for the market in the same slot is refused. -/
def OnePriceInASlot : Prop := ∀ d e : Cranks.Price, Positions.Limits d.mkt.before → d.ok →
  e.mkt.before = d.mkt.after → Positions.Limits e.mkt.before → e.c.slot = d.c.slot → ¬ e.ok

def Promises : Prop := NobodyIsNamed ∧ OnlyTheirAccounts ∧ PortfolioText.UpToDateAfterwards ∧
  PortfolioText.UpToDateMeansNothingToDo ∧ PaidMeansSameResult ∧ OrderExample ∧
  OnePriceInASlot
end Percolator.Audit.Keepers
