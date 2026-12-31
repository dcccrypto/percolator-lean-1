import Percolator.Core.Proofs.DexSol
import Percolator.Core.Proofs.SaneStep
import Percolator.Core.Proofs.WithdrawMoney

/-! # Op 7 keeps `Sane` -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Withdraw
open LeanSVM LeanSVM.Verify
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.Withdraw
open Percolator.Core.Impl

/-- Every market and portfolio is the same record as before, with the same positions and sums; free money may differ. -/
theorem sane_same {c c' : Chain} {pid dex : Pubkey} (sane : Sane c pid dex)
    (market : ∀ k, MarketOf c' pid dex k ↔ MarketOf c pid dex k)
    (portfolio : ∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k)
    (record : ∀ k, MarketOf c pid dex k → marketAt c' k = marketAt c k)
    (legs : ∀ p, PortfolioOf c pid dex p → ∀ j < 8,
      positionIn (c'.acctOrEmpty p).data j = positionIn (c.acctOrEmpty p).data j)
    (totals : ∀ p, PortfolioOf c pid dex p → SumsExact (c.acctOrEmpty p).data →
      SumsExact (c'.acctOrEmpty p).data)
    (rich : ∀ k, MarketOf c pid dex k ∨ PortfolioOf c pid dex k → (c.acctOrEmpty k).lamports ≠ 0 →
      (c'.acctOrEmpty k).lamports ≠ 0)
    (dexSol : DexOf c' pid dex → (c'.acctOrEmpty dex).lamports ≠ 0)
    (later : c.slot.toNat ≤ c'.slot.toNat := by exact Nat.le_refl _) :
    Sane c' pid dex := by
  obtain ⟨sums, shapes, limits, live⟩ := sane
  have held : ∀ p, PortfolioOf c pid dex p → positions c' p = positions c p := fun p h => by
    unfold positions
    exact congrArg _ (List.map_congr_left fun j hj => legs p h j (List.mem_range.mp hj))
  refine ⟨fun ps once all k isM => ?_, fun p isP => ?_, fun k isM => ?_, fun k is => ?_⟩
  · have old := fun p hp => (portfolio p).mp (all p hp)
    have isM := (market k).mp isM
    have same (f : Rec.Leg → Nat) : heldIn c' ps k f = heldIn c ps k f := by
      unfold heldIn
      exact congrArg _ (List.map_congr_left fun p hp => by rw [held p (old p hp)])
    simp only [same, record k isM]
    exact sums ps once old k isM
  · have isP := (portfolio p).mp isP
    obtain ⟨exact_, free, once, each⟩ := shapes p isP
    refine ⟨totals p isP exact_, fun j hj => ?_, ?_, fun l hl => ?_⟩
    · rw [legs p isP j hj]
      exact free j hj
    · rw [held p isP]
      exact once
    · rw [held p isP] at hl
      have := each l hl
      rw [market, record _ this.1]
      exact this
  · have isM := (market k).mp isM
    rw [record k isM]
    exact ⟨(limits k isM).1, Nat.le_trans (limits k isM).2 later⟩
  · rcases is with ⟨rfl, isDex⟩ | is
    · exact dexSol isDex
    have is := is.imp (market k).mp (portfolio k).mp
    exact rich k is (live k (.inr is))

/-- The sums in the header are about the positions, and none of them is the free money. -/
theorem totals_capital {a b : ByteArray} {v : UInt64}
    (header : Rec.Portfolio.readBytes b = { Rec.Portfolio.readBytes a with capital := v, bankrupt := 0 })
    (legs : ∀ j < 8, positionIn b j = positionIn a j) (h : SumsExact a) : SumsExact b := by
  have sum (f : Rec.Leg → UInt64) : sumOf f b = sumOf f a := by
    rw [SaneStep.header_sum, SaneStep.header_sum]
    refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
    simp only [SaneStep.active, legs j (List.mem_range.mp hj)]
  unfold SumsExact at h ⊢
  dsimp only at h ⊢
  rw [header, sum, sum, sum]
  refine ⟨h.1, h.2.1, h.2.2.1, fun j hj => ?_⟩
  rw [legs j hj]
  exact h.2.2.2 j hj

/-- A token account has the size of a token account afterwards, or it is gone. -/
theorem Did.after_size {d : Call} (p : Did d) (ok : d.ok) {k : Pubkey} (h : k = d.dest.key ∨ k = d.vault.key) :
    (d.after.acctOrEmpty k).data.size = 165 ∨ (d.after.acctOrEmpty k).data.size = 0 := by
  have before : (d.c.acctOrEmpty k).data.size = 165 := by
    rcases h with rfl | rfl
    · exact p.destSize
    · exact p.vaultSize
  have now : (d.committed.acctOrEmpty k).data.size = 165 := by
    rcases h with rfl | rfl
    · exact p.paid.destinationBytes.2.1.trans before
    · exact p.paid.sourceBytes.2.1.trans before
  rw [d.after_eq ok]
  unfold Chain.acctOrEmpty at now ⊢
  unfold removeEmptied
  dsimp only
  cases found : d.committed.accts k with
  | none =>
    rw [found] at now
    exact absurd (show 0 = 165 from now) (by decide)
  | some a =>
    rw [found] at now
    dsimp only
    by_cases gone : a.lamports = 0 ∧ ¬ SameAcct (d.committed.acctOrEmpty k) (d.c.acctOrEmpty k)
    · rw [ite_eq_left gone]
      exact .inr rfl
    · rw [ite_eq_right gone]
      exact .inl now

/-- So it is no record of this program. -/
theorem Did.noRecord {d : Call} (p : Did d) (ok : d.ok) {k dex : Pubkey} (h : k = d.dest.key ∨ k = d.vault.key) :
    (¬ MarketOf d.c d.pid dex k ∧ ¬ PortfolioOf d.c d.pid dex k) ∧
    ¬ MarketOf d.after d.pid dex k ∧ ¬ PortfolioOf d.after d.pid dex k := by
  have no {c : Chain} (s : (c.acctOrEmpty k).data.size = 165 ∨ (c.acctOrEmpty k).data.size = 0) :
      ¬ MarketOf c d.pid dex k ∧ ¬ PortfolioOf c d.pid dex k :=
    s.elim
      (fun s => ⟨fun h => absurd (s.symm.trans h.2.1) (by decide), fun h => absurd (s.symm.trans h.2.1) (by decide)⟩)
      fun s => ⟨fun h => absurd (s.symm.trans h.2.1) (by decide), fun h => absurd (s.symm.trans h.2.1) (by decide)⟩
  have before : (d.c.acctOrEmpty k).data.size = 165 := by
    rcases h with rfl | rfl
    · exact p.destSize
    · exact p.vaultSize
  exact ⟨no (.inl before), no (p.after_size ok h)⟩

/-- `Sane` speaks only of the markets and portfolios of its DEX, and of the DEX's SOL: if each record, before or after,
    is the same account in both chains, and the DEX holds SOL, it stays. -/
theorem sane_records_dex {c c' : Chain} {pid dex : Pubkey} (sane : Sane c pid dex)
    (same : ∀ k, MarketOf c pid dex k ∨ PortfolioOf c pid dex k ∨ MarketOf c' pid dex k ∨ PortfolioOf c' pid dex k →
      c'.acctOrEmpty k = c.acctOrEmpty k)
    (dexSol : DexOf c' pid dex → (c'.acctOrEmpty dex).lamports ≠ 0)
    (later : c.slot.toNat ≤ c'.slot.toNat := by exact Nat.le_refl _) :
    Sane c' pid dex := by
  have market : ∀ k, MarketOf c' pid dex k ↔ MarketOf c pid dex k := fun k => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have eq := same k (.inr (.inr (.inl h)))
      unfold MarketOf marketAt at h ⊢
      rwa [eq] at h
    · have eq := same k (.inl h)
      unfold MarketOf marketAt at h ⊢
      rwa [eq]
  have portfolio : ∀ k, PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k := fun k => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have eq := same k (.inr (.inr (.inr h)))
      unfold PortfolioOf portfolioAt at h ⊢
      rwa [eq] at h
    · have eq := same k (.inr (.inl h))
      unfold PortfolioOf portfolioAt at h ⊢
      rwa [eq]
  refine sane_same sane market portfolio (fun k h => ?_) (fun p h j _ => ?_) (fun p h sums => ?_)
    (fun k h rich => ?_) dexSol later
  · unfold marketAt
    rw [same k (.inl h)]
  · rw [same p (.inr (.inl h))]
  · rwa [same p (.inr (.inl h))]
  · rwa [same k (h.imp id .inl)]

/-- The same, when the DEX account is the same too. -/
theorem sane_records {c c' : Chain} {pid dex : Pubkey} (sane : Sane c pid dex)
    (same : ∀ k, k = dex ∧ DexOf c' pid k ∨ MarketOf c pid dex k ∨ PortfolioOf c pid dex k ∨ MarketOf c' pid dex k ∨
      PortfolioOf c' pid dex k → c'.acctOrEmpty k = c.acctOrEmpty k)
    (later : c.slot.toNat ≤ c'.slot.toNat := by exact Nat.le_refl _) :
    Sane c' pid dex :=
  sane_records_dex sane (fun k is => same k (.inr is))
    (fun isDex => dex_rich (sane.2.2.2 dex) rfl isDex (same dex (.inl ⟨rfl, isDex⟩))) later

theorem keepsSane (d : Call) (ok : d.ok) (dex : Pubkey) (sane : Sane d.c d.pid dex) :
    Sane d.after d.pid dex := by
  have p := did ok
  have new := p.pflAfter ok
  have pflSize : d.pfl.old.data.size = Rec.Portfolio.accountSize.toNat := p.isPortfolio.2.2.1
  have owner : d.pfl.new.owner = d.pfl.old.owner := by rw [new]
  have size : d.pfl.new.data.size = d.pfl.old.data.size := by
    rw [new]
    exact Words.put_size ..
  have sol : d.pfl.new.lamports = d.pfl.old.lamports := by rw [new]
  have header : portfolioAt d.after d.pfl.key =
      { portfolioAt d.c d.pfl.key with capital := d.pfl.before.capital - d.amount, bankrupt := 0 } := by
    change Rec.Portfolio.readBytes d.pfl.new.data = _
    rw [new]
    exact capital_written pflSize
  have cases_ : ∀ k, k = d.pfl.key ∨ ((¬ MarketOf d.c d.pid dex k ∧ ¬ PortfolioOf d.c d.pid dex k) ∧
      ¬ MarketOf d.after d.pid dex k ∧ ¬ PortfolioOf d.after d.pid dex k) ∨
      d.after.acctOrEmpty k = d.c.acctOrEmpty k := fun k => by
    by_cases a : k = d.pfl.key
    · exact .inl a
    by_cases b : k = d.dest.key ∨ k = d.vault.key
    · exact .inr (.inl (p.noRecord ok b))
    refine .inr (.inr (d.after_of_onlyChanges ok p.only ?_))
    simpa only [List.mem_cons, List.not_mem_nil, or_false, not_or] using ⟨a, not_or.mp b⟩
  have pflNoMarket {c : Chain} (s : (c.acctOrEmpty d.pfl.key).data.size = Rec.Portfolio.accountSize.toNat) :
      ¬ MarketOf c d.pid dex d.pfl.key := fun h => absurd (s.symm.trans h.2.1) (by decide)
  have legs : ∀ k, PortfolioOf d.c d.pid dex k → ∀ j < 8,
      positionIn (d.after.acctOrEmpty k).data j = positionIn (d.c.acctOrEmpty k).data j := fun k is j hj => by
    rcases cases_ k with rfl | ⟨no, -⟩ | same
    · exact (yourFreeMoneyPays d ok).2.2.1 j hj
    · exact absurd is no.2
    · rw [same]
  refine sane_same (later := Percolator.DexSol.later d ok) sane (fun k => ?_) (fun k => ?_) (fun k is => ?_) legs
      (fun k is exact_ => ?_) (fun k is live => ?_)
    fun isDex => ?_
  · rcases cases_ k with rfl | ⟨no, no'⟩ | same
    · exact iff_of_false (pflNoMarket (size.trans pflSize)) (pflNoMarket pflSize)
    · exact iff_of_false no'.1 no.1
    · simp only [MarketOf, marketAt, same]
  · rcases cases_ k with rfl | ⟨no, no'⟩ | same
    · unfold PortfolioOf
      rw [header, show (d.after.acctOrEmpty d.pfl.key).owner = _ from owner,
        show (d.after.acctOrEmpty d.pfl.key).data.size = _ from size,
        show byteArrayReadU32 (d.after.acctOrEmpty d.pfl.key).data 0 = _ from capital_marker new p.isPortfolio.2.2.1,
        show byteArrayReadU32 (d.c.acctOrEmpty d.pfl.key).data 0 = _ from p.isPortfolio.2.2.2]
      exact Iff.rfl
    · exact iff_of_false no'.2 no.2
    · simp only [PortfolioOf, portfolioAt, same]
  · rcases cases_ k with rfl | ⟨no, -⟩ | same
    · exact absurd is (pflNoMarket pflSize)
    · exact absurd is no.1
    · simp only [marketAt, same]
  · rcases cases_ k with rfl | ⟨no, -⟩ | same
    · exact totals_capital header (legs _ is) exact_
    · exact absurd is no.2
    · rw [same]
      exact exact_
  · rcases cases_ k with rfl | ⟨no, -⟩ | same
    · exact fun z => live (sol.symm.trans z)
    · exact (is.elim no.1 no.2).elim
    · rw [same]
      exact live
  · have ne : dex ≠ d.pfl.key := ne_dex_size isDex (size.trans pflSize) (by decide)
    have out : ¬ (dex = d.dest.key ∨ dex = d.vault.key) := fun token =>
      (p.after_size ok token).elim (fun z => ne_dex_size isDex z (by decide) rfl)
        fun z => ne_dex_size isDex z (by decide) rfl
    have kept : d.after.acctOrEmpty dex = d.c.acctOrEmpty dex := by
      refine d.after_of_onlyChanges ok p.only ?_
      simpa only [List.mem_cons, List.not_mem_nil, or_false, not_or] using ⟨ne, not_or.mp out⟩
    exact dex_rich (sane.2.2.2 dex) rfl isDex kept

end Percolator.Core.Proofs.Withdraw
