import Percolator.Core.Proofs.SaneLimits
import Percolator.Core.Proofs.TradeSentence11

/-!
# A trade keeps `Sane` in every DEX, and the rules of lent cross-margin buffer
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.TradeDone

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslArith Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.TradeText
open Percolator.Core.Impl.TradeFill

/-- A trade changes no market and no portfolio of another DEX. -/
theorem other_dex {d : Deal} {matcher : List Pubkey} (done : Done d matcher) {dex : Pubkey} (ne : dex ≠ d.dex)
    (k : Pubkey) :
    (MarketOf d.after d.pid dex k ∨ MarketOf d.before d.pid dex k ∨ PortfolioOf d.after d.pid dex k ∨
      PortfolioOf d.before d.pid dex k) → d.after.acctOrEmpty k = d.before.acctOrEmpty k := by
  intro any
  have sizes : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
  -- a record of this DEX before or after the trade is none of the other
  have notRecord (rec_ : MarketOf d.before d.pid d.dex k ∨ PortfolioOf d.before d.pid d.dex k) : False := by
    have after : MarketOf d.after d.pid d.dex k ∨ PortfolioOf d.after d.pid d.dex k :=
      rec_.imp (kinds_after done k).1.mpr (kinds_after done k).2.1.mpr
    rcases any with h | h | h | h
    · rcases after with a | a
      · exact ne (h.2.2.2.symm.trans a.2.2.2)
      · exact sizes (a.2.1.symm.trans h.2.1)
    · rcases rec_ with a | a
      · exact ne (h.2.2.2.symm.trans a.2.2.2)
      · exact sizes (a.2.1.symm.trans h.2.1)
    · rcases after with a | a
      · exact sizes (h.2.1.symm.trans a.2.1)
      · exact ne (h.2.2.2.symm.trans a.2.2.2)
    · rcases rec_ with a | a
      · exact sizes (h.2.1.symm.trans a.2.1)
      · exact ne (h.2.2.2.symm.trans a.2.2.2)
  have a : k ≠ d.a := fun e => notRecord (e ▸ .inr done.records.1)
  have b : k ≠ d.b := fun e => notRecord (e ▸ .inr done.records.2)
  have m : k ∉ d.fills.map (·.market) := fun h => by
    obtain ⟨f, mem, e⟩ := List.mem_map.mp h
    exact notRecord (.inl (e ▸ (done.markets f mem).1))
  rcases stranger_of done a b m with keep | ⟨o1, o2⟩
  · exact keep
  · rcases any with h | h | h | h
    · exact absurd h (o2 _).1
    · exact absurd h.1 o1
    · exact absurd h (o2 _).2
    · exact absurd h.1 o1

/-- What is true in another DEX stays true. -/
theorem sane_other {d : Deal} {matcher : List Pubkey} (done : Done d matcher) {dex : Pubkey} (ne : dex ≠ d.dex)
    (sane : Sane d.before d.pid dex) : Sane d.after d.pid dex := by
  have keep := other_dex done ne
  have market (k : Pubkey) : MarketOf d.after d.pid dex k ↔ MarketOf d.before d.pid dex k := by
    constructor <;> intro h
    · have e := keep k (.inl h)
      unfold MarketOf marketAt at h ⊢
      rwa [e] at h
    · have e := keep k (.inr (.inl h))
      unfold MarketOf marketAt at h ⊢
      rwa [e]
  have portfolio (k : Pubkey) : PortfolioOf d.after d.pid dex k ↔ PortfolioOf d.before d.pid dex k := by
    constructor <;> intro h
    · have e := keep k (.inr (.inr (.inl h)))
      unfold PortfolioOf portfolioAt at h ⊢
      rwa [e] at h
    · have e := keep k (.inr (.inr (.inr h)))
      unfold PortfolioOf portfolioAt at h ⊢
      rwa [e]
  have marketSame (k : Pubkey) (isM : MarketOf d.before d.pid dex k) : marketAt d.after k = marketAt d.before k := by
    unfold marketAt
    rw [keep k (.inr (.inl isM))]
  refine ⟨fun ps nodup all k isM => ?_, fun p isP => ?_, fun k isM => ?_, fun k is => ?_⟩
  · have isM0 := (market k).mp isM
    have all0 : ∀ p ∈ ps, PortfolioOf d.before d.pid dex p := fun p hp => (portfolio p).mp (all p hp)
    have held (g : Rec.Leg → Nat) : heldIn d.after ps k g = heldIn d.before ps k g := by
      unfold heldIn
      refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
      unfold positions
      rw [keep p (.inr (.inr (.inr (all0 p hp))))]
    dsimp only
    rw [marketSame k isM0, held, held, held, held]
    exact sane.1 ps nodup all0 k isM0
  · have isP0 := (portfolio p).mp isP
    have acct := keep p (.inr (.inr (.inr isP0)))
    have pos : positions d.after p = positions d.before p := by unfold positions; rw [acct]
    have shape := sane.2.1 p isP0
    refine ⟨by rw [acct]; exact shape.1, by rw [acct]; exact shape.2.1, by rw [pos]; exact shape.2.2.1,
      fun l hl => ?_⟩
    rw [pos] at hl
    obtain ⟨m, rest⟩ := shape.2.2.2 l hl
    exact ⟨(market _).mpr m, by rw [marketSame _ m]; exact rest⟩
  · have isM0 := (market k).mp isM
    rw [marketSame k isM0, done.slot]
    exact ⟨sane.limits k isM0, sane.premiumPast k isM0⟩
  · rcases is with ⟨eDex, isDex⟩ | is
    · exact dex_rich (sane.2.2.2 k) eDex isDex (dex_after done isDex)
    have is0 : MarketOf d.before d.pid dex k ∨ PortfolioOf d.before d.pid dex k :=
      is.imp (market k).mp (portfolio k).mp
    rw [keep k (is0.elim (fun h => .inr (.inl h)) (fun h => .inr (.inr (.inr h))))]
    exact sane.2.2.2 k (.inr is0)

/-- Lent cross-margin buffer in a traded market: the pool stays empty or nothing is lent, and limit 0 lends nothing. -/
theorem lending_after_fill {d : Deal} {matcher : List Pubkey} (done : Done d matcher)
    (sane : Sane d.before d.pid d.dex) {f : Fill} (mem : f ∈ d.fills) (old : Lending (f.m d.before)) :
    Lending (f.m d.after) := by
  obtain ⟨either, limit, ratio⟩ := old
  obtain ⟨m', a', b', ta, tb, lockB, lockS, fd⟩ := filled done mem
  have now : f.m d.after = marketWith (f.m d.before) m' := fd.market
  obtain ⟨heldShort, heldLong, x, y, -, -, -, -, -, -, -, -, -, -, -, book, -⟩ :=
    (Proofs.TradeFill.fill_ok fd.run).parts
  have empty := (bookBoth_kept book).1.empty either
  have most := (limits_after done sane mem fd.run).2.2
  rw [now]
  refine ⟨empty, fun none_ => ?_, ratio⟩
  have bps : (f.m d.before).maxFrontBps = 0 := none_
  have zero : (f.m d.before).crossMarginLent.toNat = 0 := by rw [limit bps]; rfl
  refine UInt64.toNat_inj.mp ?_
  change m'.pool.lent.toNat = 0
  have z : (f.m d.before).maxFrontBps.toNat = 0 := by rw [bps]; rfl
  rw [zero, z, Nat.mul_zero, Nat.zero_div] at most
  exact Nat.le_zero.mp most

/-- **A trade keeps what is always true**, in every DEX, and the rules of lent cross-margin buffer. -/
theorem keepsSane {d : Deal} {matcher : List Pubkey} (done : Done d matcher)
    (sane : Sane d.before d.pid d.dex) :
    (∀ dex, Sane d.before d.pid dex → Sane d.after d.pid dex) ∧
    (∀ dex, (∀ k, MarketOf d.before d.pid dex k → Lending (marketAt d.before k)) →
      ∀ k, MarketOf d.after d.pid dex k → Lending (marketAt d.after k)) := by
  refine ⟨fun dex s => ?_, fun dex old k isM => ?_⟩
  · by_cases e : dex = d.dex
    · rw [e]
      exact sane_after done sane
    · exact sane_other done e s
  by_cases traded : k ∈ d.fills.map (·.market)
  · obtain ⟨f, mem, rfl⟩ := List.mem_map.mp traded
    have isM0 := (done.markets f mem).1
    have same : dex = d.dex := isM.2.2.2.symm.trans ((kinds_after done f.market).1.mpr isM0).2.2.2
    exact lending_after_fill done sane mem (old _ (same ▸ isM0))
  have keep : d.after.acctOrEmpty k = d.before.acctOrEmpty k := by
    by_cases e : dex = d.dex
    · subst e
      have isM0 := (kinds_after done k).1.mp isM
      have sizes : Rec.Portfolio.accountSize.toNat ≠ Rec.Market.size.toNat := by decide
      have a : k ≠ d.a := fun h => sizes ((h ▸ done.records.1).2.1.symm.trans isM0.2.1)
      have b : k ≠ d.b := fun h => sizes ((h ▸ done.records.2).2.1.symm.trans isM0.2.1)
      rcases stranger_of done a b traded with h | ⟨h, -⟩
      · exact h
      · exact absurd isM0.1 h
    · exact other_dex done e k (.inl isM)
  have m : marketAt d.after k = marketAt d.before k := by unfold marketAt; rw [keep]
  rw [m]
  refine old k ?_
  unfold MarketOf marketAt at isM ⊢
  rwa [keep] at isM

end Percolator.Core.Proofs.TradeDone
