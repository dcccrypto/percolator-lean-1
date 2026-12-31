import Percolator.Core.Proofs.DexSol
import Percolator.Core.Proofs.Booked
import Percolator.Core.Proofs.CreateMarket
import Percolator.Core.Proofs.MarketWrites
import Percolator.Core.Proofs.SaneStep

/-! # Op 2 keeps `Sane`, and the new market records no money -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.CreateMarket
open LeanSVM LeanSVM.Verify
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.CreateMarket Percolator.Core.Impl.CreateMarket

/-- An account that was no record becomes a market within the limits. Every other account is as before, or it was no
    market and no portfolio, and is none now. -/
theorem sane_new {c c' : Chain} {pid dex new : Pubkey} (sane : Sane c pid dex)
    (fresh : ¬ MarketOf c pid dex new) (none_ : ¬ PortfolioOf c' pid dex new)
    (limits : Limits (marketAt c' new) ∧ (marketAt c' new).premiumSlot.toNat ≤ c'.slot.toNat)
    (live : (c'.acctOrEmpty new).lamports ≠ 0)
    (dexSol : DexOf c' pid dex → (c'.acctOrEmpty dex).lamports ≠ 0)
    (rest : ∀ k, k ≠ new → c'.acctOrEmpty k = c.acctOrEmpty k ∨
      ¬ MarketOf c' pid dex k ∧ ¬ PortfolioOf c' pid dex k ∧ ¬ MarketOf c pid dex k)
    (later : c.slot.toNat ≤ c'.slot.toNat := by exact Nat.le_refl _) :
    Sane c' pid dex := by
  obtain ⟨sums, shapes, limited, alive⟩ := sane
  have market : ∀ k, k ≠ new → MarketOf c' pid dex k → MarketOf c pid dex k ∧ marketAt c' k = marketAt c k :=
    fun k ne is => (rest k ne).elim
      (fun same => by
        simp only [MarketOf, marketAt, same] at is ⊢
        exact ⟨is, trivial⟩)
      fun no => absurd is no.1
  have portfolio : ∀ p, PortfolioOf c' pid dex p →
      PortfolioOf c pid dex p ∧ c'.acctOrEmpty p = c.acctOrEmpty p := fun p is => by
    rcases rest p (fun e => none_ (e ▸ is)) with same | no
    · simp only [PortfolioOf, portfolioAt, same] at is ⊢
      exact ⟨is, trivial⟩
    · exact absurd is no.2.1
  have held : ∀ p, PortfolioOf c' pid dex p → positions c' p = positions c p := fun p is => by
    simp only [positions, (portfolio p is).2]
  refine ⟨fun ps once all k isM => ?_, fun p isP => ?_, fun k isM => ?_, fun k is => ?_⟩
  · have old := fun p hp => (portfolio p (all p hp)).1
    have same (f : Rec.Leg → Nat) : heldIn c' ps k f = heldIn c ps k f := by
      unfold heldIn
      exact congrArg _ (List.map_congr_left fun p hp => by rw [held p (all p hp)])
    by_cases e : k = new
    · subst e
      -- a position names a real market, so nobody can have one here
      have zero (f : Rec.Leg → Nat) : heldIn c ps k f = 0 := by
        rw [SaneStep.heldIn_eq]
        refine List.sum_eq_zero_iff_forall_eq_nat.mpr fun x hx => ?_
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        have empty : (positions c p).filter (·.market = k) = [] := List.filter_eq_nil_iff.mpr fun l hl named => by
          have real := ((shapes p (old p hp)).2.2.2 l hl).1
          rw [of_decide_eq_true named] at real
          exact fresh real
        unfold SaneStep.own
        rw [empty]
        rfl
      simp only [same, zero, Nat.zero_le, and_self]
    · obtain ⟨was, record⟩ := market k e isM
      simp only [same, record]
      exact sums ps once old k was
  · obtain ⟨was, same⟩ := portfolio p isP
    obtain ⟨exact_, free, once, each⟩ := shapes p was
    rw [same, held p isP]
    refine ⟨exact_, free, once, fun l hl => ?_⟩
    have this := each l hl
    have real := this.1
    rcases rest l.market (fun e => fresh (e ▸ real)) with same | no
    · simp only [MarketOf, marketAt, same] at this ⊢
      exact this
    · exact absurd real no.2.2
  · by_cases e : k = new
    · subst e
      exact limits
    · obtain ⟨was, record⟩ := market k e isM
      rw [record]
      exact ⟨(limited k was).1, Nat.le_trans (limited k was).2 later⟩
  · rcases is with ⟨rfl, isDex⟩ | is
    · exact dexSol isDex
    by_cases e : k = new
    · subst e
      exact live
    · rcases rest k e with same | no
      · simp only [MarketOf, PortfolioOf, marketAt, portfolioAt, same] at is ⊢
        exact alive k (.inr is)
      · exact (is.elim no.1 no.2.1).elim

/-- The rules that Op 2 accepts are within the limits of the program. -/
theorem new_limits {t : Terms} (s : Sound t) (number now : UInt64) (dex oracle : Pubkey) (numbered : number ≠ 0) :
    Limits (marketOf ⟨t, number, dex, oracle⟩ now) := by
  have mm := gap s
  obtain ⟨covers, one, im, -, move, -, -, least, minMm, -, -, fee, front, -, -, -, keys, -⟩ := s
  have front' := UInt64.le_iff_toNat_le.mp front
  change _ ≤ 10000 at front'
  have zero (x : UInt64) : (0 : UInt64) ≤ x := UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)
  have premium (n : Nat) : ((PREM_ZERO.toNat : Int) - PREM_ZERO.toNat).natAbs ≤ n := by
    rw [Int.sub_self]
    exact Nat.zero_le _
  refine ⟨fun _ => rfl, zero _, zero _, zero _, zero _, zero _, zero _, ?_, ?_, im, fee, ?_, minMm, move, zero _,
    premium _, premium _, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
    fun _ => rfl, fun _ => ⟨.inl rfl, .inl rfl⟩, keys, numbered, .inl rfl, fun _ => rfl, zero _⟩
  · exact Nat.zero_le _
  · refine ⟨?_, ?_, least, covers⟩ <;> rw [UInt64.le_iff_toNat_le]
    · change t.liqFeeBps.toNat ≤ t.mmBps.toNat
      omega
    · change t.mmBps.toNat ≤ t.imBps.toNat
      omega
  · change t.maxFrontBps.toUInt16.toNat ≤ 10000
    rw [UInt64.toNat_toUInt16]
    exact Nat.le_trans (Nat.mod_le _ _) front'

/-- What the accounts of the call were and are, for any dex. -/
theorem accounts (d : Call) (ok : d.ok) (dex : Pubkey) :
    ¬ MarketOf d.c d.pid dex d.market.key ∧ ¬ PortfolioOf d.c d.pid dex d.market.key ∧
    ¬ PortfolioOf d.after d.pid dex d.market.key ∧
    (d.c.acctOrEmpty d.dex.key).data.size = 80 ∧ (d.after.acctOrEmpty d.dex.key).data.size = 80 := by
  have allowed := (works d).mp ok
  have old : IsRecord d.market.old d.pid Rec.Market.size 0 := allowed.2.2.2.2.2.2.2.2.1
  have dexIs : IsRecord d.dex.old d.pid Rec.Dex.size Rec.Dex.marker := allowed.2.2.2.2.2.2.1
  obtain ⟨-, -, -, -, newD, -⟩ := effect d ok
  refine ⟨fun h => absurd (old.2.2.2.symm.trans h.2.2.1) (by decide),
    fun h => absurd (old.2.2.1.symm.trans h.2.1) (by decide),
    fun h => absurd ((exactlyAsAsked d ok).2.1.2.2.1.symm.trans h.2.1) (by decide), dexIs.2.2.1, ?_⟩
  change d.dex.new.data.size = 80
  rw [newD, DslLifecycle.applyWordsBytes_size]
  exact dexIs.2.2.1

theorem other (d : Call) (ok : d.ok) {k : Pubkey} (a : k ≠ d.dex.key) (b : k ≠ d.market.key) :
    d.after.acctOrEmpty k = d.c.acctOrEmpty k :=
  d.after_of_onlyChanges ok (effect d ok).1 (by
    simpa only [List.mem_cons, List.not_mem_nil, or_false, not_or] using ⟨a, b⟩)

theorem keepsSane (d : Call) (ok : d.ok) (dex : Pubkey) (sane : Positions.Sane d.c d.pid dex) :
    Positions.Sane d.after d.pid dex := by
  have allowed := (works d).mp ok
  obtain ⟨fresh, -, none_, before, now⟩ := accounts d ok dex
  refine sane_new sane fresh none_ ?_ (exactlyAsAsked d ok).2.1.1 (fun isDex => ?_) (fun k ne => ?_)
      (Percolator.DexSol.later d ok)
  · rw [show marketAt d.after d.market.key = _ from market_is d ok]
    exact ⟨new_limits allowed.2.2.2.2.2.2.2.2.2.2.2 _ _ _ _
      (UInt64.pos_iff_ne_zero.mp allowed.2.2.2.2.2.2.2.2.2.1), Nat.zero_le _⟩
  · by_cases e : dex = d.dex.key
    · subst e
      obtain ⟨-, -, only, -, -, -⟩ := effect d ok
      change d.dex.new.lamports ≠ 0
      rw [only.2.1]
      exact only.1
    have out : dex ≠ d.market.key := ne_dex_size isDex
      (show (d.after.acctOrEmpty d.market.key).data.size = Rec.Market.size.toNat from
        (exactlyAsAsked d ok).2.1.2.2.1) (by decide)
    exact dex_rich (sane.2.2.2 dex) rfl isDex (other d ok e out)
  · by_cases e : k = d.dex.key
    · subst e
      exact .inr ⟨fun h => absurd (now.symm.trans h.2.1) (by decide),
        fun h => absurd (now.symm.trans h.2.1) (by decide), fun h => absurd (before.symm.trans h.2.1) (by decide)⟩
    · exact .inl (other d ok e ne)

theorem theMoneyIsThere :
    ∀ d : Call, d.ok → ∀ dex vault, vault ≠ d.market.key →
    MoneyBooked d.pid dex vault [d.market.key] d.c d.after := by
  intro d ok dex vault ne
  obtain ⟨noMarket, noPortfolio, none_, before, now⟩ := accounts d ok dex
  have was : owedBy d.c d.pid dex d.market.key = 0 := (ite_eq_right noMarket).trans (ite_eq_right noPortfolio)
  have is_ : owedBy d.after d.pid dex d.market.key = 0 := by
    unfold owedBy
    dsimp only
    rw [show marketAt d.after d.market.key = _ from market_is d ok]
    split
    · rfl
    · rfl
  have still : tokens d.after vault = tokens d.c vault := by
    by_cases e : vault = d.dex.key
    · subst e
      obtain ⟨-, -, only, -, newD, -⟩ := effect d ok
      have owner : (d.after.acctOrEmpty d.dex.key).owner = (d.c.acctOrEmpty d.dex.key).owner := by
        change d.dex.new.owner = _
        rw [only.2.1]
        rfl
      have amount : (d.after.acctOrEmpty d.dex.key).splAmount = (d.c.acctOrEmpty d.dex.key).splAmount := by
        change byteArrayReadU64 d.dex.new.data 64 = byteArrayReadU64 d.dex.old.data 64
        rw [newD, ← Words.put_eq]
        refine Words.u64_other (fun w hw => ?_) _
        rcases List.mem_singleton.mp hw with rfl
        exact .inl (show 64 + 8 ≤ (72 : UInt64).toNat by decide)
      simp only [tokens, owner, amount]
    · simp only [tokens, other d ok e ne]
  refine ⟨?_, fun k out => ?_⟩
  · simp only [owedByAll, List.map_cons, List.map_nil, was, is_, still]
  · by_cases e : k = d.dex.key
    · subst e
      rw [Booked.owedBy_size (now ▸ by decide) (now ▸ by decide), Booked.owedBy_size (before ▸ by decide)
        (before ▸ by decide)]
    · exact Booked.owedBy_same (other d ok e (by simpa using out))

end Percolator.Core.Proofs.CreateMarket
