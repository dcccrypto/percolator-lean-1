import Percolator.Core.Audit.Never
import Percolator.Core.Audit.Resolve

/-! # The books close -/
set_option autoImplicit false

namespace Percolator.Core.Audit.Books

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline Percolator.Core.Audit.Resolve

/-! ### What a debt is: what a loser who is closed leaves, in the words of `Headline` 4a -/

/-- What a position adds to its owner's free money when it is closed: what its lock holds above its maintenance margin
    once it has paid its own loss, and what its market can pay of its gain now. -/
def freed (c : Chain) (l : Rec.Leg) : Nat :=
  let m := marketAt c l.market
  let left := l.lockedMm.toNat - (-(booked c l)).toNat
  left - min left (mm l m) + payable m (m.totalPosPnl.toNat - l.posPnl.toNat + (booked c l).toNat) (booked c l).toNat
/-- The part of a loss that the free money of the whole portfolio does not pay either. Older markets are paid first. -/
def missing (c : Chain) (p : Pubkey) (l : Rec.Leg) : Nat :=
  let free := (portfolioAt c p).capital.toNat + ((positions c p).map (freed c)).sum
  shortBy c l - (free - (((positions c p).filter (·.marketId < l.marketId)).map (shortBy c)).sum)
/-- **The unpaid debt.** If `p` is closed now: what is missing in market `k` after its bankruptcy buffer is empty. -/
def debt (c : Chain) (p k : Pubkey) : Nat :=
  (((positions c p).filter (·.market = k)).map fun l => missing c p l - (marketAt c k).bankruptcyBuffer.toNat).sum

/-- What one step leaves unpaid in market `k`: only Op 12 (close a broke portfolio, its second account) can. -/
def newDebt (k : Pubkey) (c : Chain) : TxEntry → Nat
  | .ours metas _ data _ =>
    if byteArrayRead data 0 = IxOp.liquidate then (metas[1]?.elim 0 fun p => debt c p.key k) else 0
  | .other _ => 0

/-- **A history, and the sum `X` of the debts that stayed unpaid in market `k` on the way**, in millionths of a dollar.
    It starts anew with each market. Every history of `Headline` 4b has one, and no other has (`EveryHistoryHasItsDebts`). -/
inductive Unpaid (dep : Deployment) (dex k : Pubkey) : Chain → Nat → Prop where
  | start {c : Chain} (entry : dep.entrypoint = Percolator.Core.program) (ne : dep.progId ≠ systemProgId)
      (new : StartsNew dep.progId c) : Unpaid dep dex k c 0
  | step {a b : Chain} {e : TxEntry} {X : Nat} (before : Unpaid dep dex k a X) (fits : LossesFit a dep.progId dex k)
      (one : EntryStep dep a e b) :
      Unpaid dep dex k b (if MarketOf b dep.progId dex k then X + newDebt k a e else 0)
  | reap {c : Chain} {X : Nat} (before : Unpaid dep dex k c X) : Unpaid dep dex k (reapZeroLamportAccounts c) X
  | time {c c' : Chain} {X : Nat} (before : Unpaid dep dex k c X) (slot : c.slot.toNat ≤ c'.slot.toNat)
      (accts : c'.accts = c.accts) : Unpaid dep dex k c' X

/-- **1. While a market is active, nobody has left an unpaid debt in it.** An unpaid debt starts the wind-down. -/
def NoDebtWhileActive : Prop := ∀ (dep : Deployment) (dex k : Pubkey) (c : Chain) (X : Nat),
  Unpaid dep dex k c X → MarketOf c dep.progId dex k → (marketAt c k).status = STATUS_ACTIVE → X = 0

/-- What a gain misses at the ratio of a resolved market. Each gain is rounded down by itself (`ClaimCall.pay`). -/
def missed (m : Rec.Market) (gain : Nat) : Nat := gain - gain * m.resolvedNum.toNat / m.resolvedDen.toNat

/-- **2. All winners together.** -/
def TheWinnersMissOnlyDebts : Prop := ∀ (dep : Deployment) (d : ResolveCall) (X : Nat), d.pid = dep.progId → d.ok →
  Unpaid dep d.mkt.before.dex d.mkt.key d.c X →
  let m := d.mkt.before
  let lost := m.crossMarginLent.toNat - (m.realizedPool.toNat - d.mkt.after.resolvedNum.toNat)
  ∃ ps : List Pubkey, ps.Nodup ∧ (∀ p ∈ ps, PortfolioOf d.c d.pid m.dex p) ∧
    (∀ p, PortfolioOf d.c d.pid m.dex p → positions d.c p ≠ [] → p ∈ ps) ∧
    let all := heldIn d.c ps d.mkt.key
    let winners := all fun l => if l.posPnl = 0 then 0 else 1
    all (fun l => missed d.mkt.after l.posPnl.toNat) + lost ≤ X + winners ∧
    all (fun l => missed d.mkt.after l.posPnl.toNat) ≤ X - m.crossMarginLent.toNat + winners

/-- **3. Each winner.** -/
def EachWinnerMissesOnlyDebts : Prop := ∀ (dep : Deployment) (d : ClaimCall) (X : Nat), d.pid = dep.progId → d.ok →
  Unpaid dep d.mkt.before.dex d.mkt.key d.c X →
  d.pay ≤ d.leg.posPnl.toNat ∧ d.leg.posPnl.toNat ≤ d.pay + X

/-- **4. Every history of `Headline` 4b has its `X`**, and no other has. -/
def EveryHistoryHasItsDebts : Prop := ∀ (dep : Deployment) (dex k : Pubkey) (c : Chain),
  ReachedWithLossesInFull dep dex k c ↔ ∃ X, Unpaid dep dex k c X

end Percolator.Core.Audit.Books
