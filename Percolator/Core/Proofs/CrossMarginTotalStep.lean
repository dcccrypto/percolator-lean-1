import Percolator.Core.Proofs.PaysRows
import Percolator.Core.Proofs.TradeCounts
import Percolator.Core.Proofs.TakeoverDone
import Percolator.Core.Proofs.TakeoverSteps

/-!
# 4e of the headline page: a market's cross-margin buffer falls only by its key

What each operation owes to 4e (`CrossMarginTotalOpStep`), 4e from it, and the obligation for a trade and a takeover. 4e
assumes only a sane DEX, so this does too.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.CrossMarginTotal

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Headline
open Percolator.Core.Proofs.Never (Kept removed crossMarginBuffer_more crossMarginBuffer_open)

/-- `CrossMarginBufferStays` for the market at `k`. -/
def Stays (sg : List Pubkey) (c c' : Chain) (k : Pubkey) : Prop :=
    CrossMarginBufferStays sg (marketAt c k) (marketAt c' k)

/-- One for each `IxOp`. -/
def CrossMarginTotalOpStep (op : UInt8) : Prop :=
    ∀ (dep : Deployment) (dex k : Pubkey) (c c' : Chain) metas sg data calls,
  dep.entrypoint = Percolator.Core.program → Sane c dep.progId dex → byteArrayRead data 0 = op →
  EntryStep dep c (.ours metas sg data calls) c' → MarketOf c dep.progId dex k → Stays sg c c' k

theorem Stays.refl {sg : List Pubkey} {c c' : Chain} {k : Pubkey} (same : marketAt c' k = marketAt c k) :
    Stays sg c c' k := crossMarginBuffer_more (Nat.le_of_eq (by rw [same])) (by rw [same])

theorem Stays.data {sg : List Pubkey} {c c' : Chain} {k : Pubkey}
    (same : (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data) : Stays sg c c' k :=
  .refl (congrArg Rec.Market.readBytes same)

/-- At the end of the transaction: Solana may have removed the account. Then nothing was in the cross-margin buffer. -/
theorem Stays.committed {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {d : Attempt entry op n} (ok : d.ok)
    {k : Pubkey} (stays : Stays d.sg d.c d.after k) : Stays d.sg d.c d.committed k := by
  by_cases gone : (d.after.acctOrEmpty k).data.size = 0
  · intro unsigned
    have old := (stays unsigned).1
    have none_ : marketAt d.after k = Rec.Market.readBytes ByteArray.empty := by
      unfold marketAt
      rw [ByteArray.size_eq_zero_iff.mp gone]
    rw [none_] at old
    have nothing : crossMarginTotal (marketAt d.c k) = 0 := Nat.le_zero.mp (old (by decide))
    refine ⟨fun _ => nothing ▸ Nat.zero_le _, fun _ _ => ?_⟩
    unfold crossMarginTotal at nothing
    omega
  · have eq := Pays.committed_after ok gone
    unfold Stays marketAt at stays ⊢
    rwa [eq]

/-- Only the accounts in `keys` change. -/
theorem Stays.of_keys {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} {d : Attempt entry op n} {k : Pubkey}
    (keys : List Pubkey) (rest : d.OnlyChanges keys) (each : k ∈ keys → Stays d.sg d.c d.committed k) :
    Stays d.sg d.c d.committed k := by
  by_cases mine : k ∈ keys
  · exact each mine
  · exact .data (by rw [rest k mine])

/-- From `Kept`, which says it of every account of a call. -/
theorem Stays.of_kept {pid dex x : Pubkey} {sg : List Pubkey} {c c' : Chain} {k : Pubkey}
    (kept : Kept pid x sg c c') (sane : Sane c pid dex) (is : MarketOf c pid dex k) : Stays sg c c' k :=
  kept.crossMarginBuffer ⟨sane.2.2.2 k (.inr (.inl is)), is.1, is.2.1, is.2.2.1⟩

theorem of_handler {op : UInt8} {run : Ptr → SolanaM Unit}
    (routed : Attempt.Routes Percolator.Core.program op run)
    (each : ∀ (d : Attempt run op 0), d.ok → ∀ dex k, Sane d.c d.pid dex → MarketOf d.c d.pid dex k →
      Stays d.sg d.c d.committed k) :
    CrossMarginTotalOpStep op := by
  intro dep dex k c c' metas sg data calls entry sane byte step is
  refine Pays.of_call routed (Q := fun b => Stays sg c b k) entry byte step (fun d ok pid same _ sgs => ?_)
  have := each d ok dex k (by rwa [pid, same]) (by rwa [pid, same])
  rwa [same, sgs] at this

/-- **4e of the headline page.** -/
theorem crossMarginBufferFallsOnlyByItsKey (each : ∀ op ∈ Percolator.Core.rows.map Prod.fst,
    CrossMarginTotalOpStep op) :
    CrossMarginBufferFallsOnlyByItsKey := by
  intro dep dex k c c' metas sg ⟨entry, sane, data, calls, step⟩ is
  obtain ⟨bounds, ran⟩ := step.ran
  rw [entry] at ran
  have listed := (Percolator.Core.onlyListed _ _ _ _ _ _ bounds ran).2
  exact each _ listed dep dex k c c' metas sg data calls entry sane rfl step is

/-! ### A trade and a takeover: cross-margin buffer is only lent -/

open Percolator.Core.Proofs.TradeDone in
/-- **Ops 11 and 23.** -/
theorem trade {d : TradeText.Deal} {matcher : List Pubkey} (done : Done d matcher) {sg : List Pubkey} {dex k : Pubkey}
    (is : MarketOf d.before d.pid dex k) : Stays sg d.before d.after k := by
  by_cases traded : k ∈ d.fills.map (·.market)
  · obtain ⟨f, mem, rfl⟩ := List.mem_map.mp traded
    obtain ⟨m', a', b', ta, tb, lockB, lockS, fd⟩ := filled done mem
    unfold Stays
    rw [fd.market]
    refine crossMarginBuffer_open (Nat.le_of_eq (Proofs.TradeEffects.fill_lent fd.run).total.symm) fun resolved => ?_
    have resolved : (f.m d.before).status = STATUS_RESOLVED := resolved
    rcases (done.header f mem).market.2 with active | winding
    · exact absurd (active.symm.trans resolved) (by decide)
    · exact absurd (winding.symm.trans resolved) (by decide)
  · have notOne : ∀ p, PortfolioOf d.before d.pid d.dex p → k ≠ p := fun p was e =>
      absurd (was.2.1.symm.trans (e ▸ is.2.1)) (by decide)
    exact .data (by rw [kept done (.inl is.1) (notOne _ done.records.1) (notOne _ done.records.2) traded])

open Percolator.Core.Impl.TradeFill in
/-- A takeover only lends cross-margin buffer, within the market's limit. -/
theorem takeover_lent {t : Impl.TradeStep.Terms} {feeBps asks gains other : UInt64} {young : Bool}
    {m m' : Book} {x y x' y' : Position} {p q p' q' : Purse}
    (run : (Impl.Takeover.takeOver t feeBps asks gains young other m x y p q).eval = .ok (m', (x', p'), (y', q'))) :
    Proofs.TradeEffects.Lent t.lendBps.toNat m.pool m'.pool := by
  obtain ⟨b, s⟩ := (Proofs.TakeoverSteps.steps_iff (i := ⟨t, feeBps, asks, gains, young, other, m, x, y, p, q⟩)
    (o := ⟨m', x', p', y', q'⟩)).mp run
  have fill := s.fill
  simp only [Proofs.TradeFill.fillTaker_eq, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at fill
  obtain ⟨⟨_, ⟨_, _⟩, _, _⟩, ran, same, -⟩ := fill
  rw [← same]
  have lent := Proofs.TradeEffects.fill_lent ran
  exact lent

open Percolator.Core.Impl.TradeFill in
/-- A takeover is handed over without a fee, so it leaves the premium. -/
theorem takeover_premium {t : Impl.TradeStep.Terms} {feeBps asks gains other : UInt64} {young : Bool}
    {m m' : Book} {x y x' y' : Position} {p q p' q' : Purse}
    (run : (Impl.Takeover.takeOver t feeBps asks gains young other m x y p q).eval = .ok (m', (x', p'), (y', q'))) :
    m'.premium = m.premium ∧ m'.premiumSlot = m.premiumSlot ∧ m'.fundingOwed = m.fundingOwed := by
  obtain ⟨b, s⟩ := (Proofs.TakeoverSteps.steps_iff (i := ⟨t, feeBps, asks, gains, young, other, m, x, y, p, q⟩)
    (o := ⟨m', x', p', y', q'⟩)).mp run
  have fill := s.fill
  simp only [Proofs.TradeFill.fillTaker_eq, Scalar.eval_ok_bind, Scalar.eval_ok_pure, Prod.mk.injEq] at fill
  obtain ⟨⟨_, ⟨_, _⟩, _, _⟩, ran, same, -⟩ := fill
  rw [← same]
  obtain ⟨_, -, still, -⟩ := Proofs.TradeEffects.fill_premium ran
  exact still fun moves => moves.2 rfl

open Percolator.Core.Proofs.TakeoverDone Percolator.Core.Proofs.TradeDone in
/-- **Op 15.** -/
theorem takeover {h : TakeoverText.Hit} (done : TakeoverDone.Done h) {sg : List Pubkey} {dex k : Pubkey}
    (is : MarketOf h.before h.pid dex k) : Stays sg h.before h.after k := by
  obtain ⟨gains, other, m', x', y', p', q', -, -, run, -, market, -, -, rest⟩ := done.calculation
  by_cases here : k = h.market
  · subst here
    have total := (takeover_lent run).total
    unfold Stays
    rw [market]
    refine crossMarginBuffer_open (Nat.le_of_eq total.symm) fun resolved => ?_
    exact absurd (done.active.1.symm.trans resolved) (by decide)
  · have notOne : ∀ p, PortfolioOf h.before h.pid h.dex p → k ≠ p := fun p was e =>
      absurd (was.2.1.symm.trans (e ▸ is.2.1)) (by decide)
    refine .data (congrArg (·.data) (rest k ?_))
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨here, notOne _ done.records.1, notOne _ done.records.2.1⟩

end Percolator.Core.Proofs.CrossMarginTotal

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.CrossMarginTotal."
