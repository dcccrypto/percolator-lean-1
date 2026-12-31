import Percolator.Core.Audit.Accounts

/-! # Every balanced instruction keeps the vault backed, and what single accounts record -/
namespace Percolator.Core.Proofs
open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Audit

/-- **What one instruction books in its own accounts `mine`.** From `c` to `c'`, what they record changes by exactly the
    tokens that moved in or out of the vault, and what any other account records stays. A trade or a refresh moves no
    tokens, so there the sum stays. -/
def MoneyBooked (pid dex vault : Pubkey) (mine : List Pubkey) (c c' : Chain) : Prop :=
  owedByAll c' pid dex mine + tokens c vault = owedByAll c pid dex mine + tokens c' vault ∧
  ∀ k ∉ mine, owedBy c' pid dex k = owedBy c pid dex k

namespace Booked

variable {c c' : Chain} {pid dex vault k : Pubkey}

theorem tokens_eq (h : (c.acctOrEmpty k).owner = splTokenProgId ∨ (c.acctOrEmpty k).owner = splToken2022ProgId) :
    tokens c k = (c.acctOrEmpty k).splAmount.toNat := ite_eq_left h

/-- By its size the account is no market and no portfolio. -/
theorem owedBy_size (h : (c.acctOrEmpty k).data.size ≠ Rec.Market.size.toNat)
    (h' : (c.acctOrEmpty k).data.size ≠ Rec.Portfolio.accountSize.toNat) : owedBy c pid dex k = 0 :=
  (ite_eq_right fun m => h m.2.1).trans (ite_eq_right fun p => h' p.2.1)

theorem owedBy_owner (h : (c.acctOrEmpty k).owner ≠ pid) : owedBy c pid dex k = 0 :=
  (ite_eq_right fun m => h m.1).trans (ite_eq_right fun p => h p.1)

/-- What a market records, for its own dex and for any other. -/
theorem owedBy_market {dx : Pubkey} (h : MarketOf c pid dex k) : owedBy c pid dx k =
    if dex = dx then (marketAt c k).realizedPool.toNat + (marketAt c k).crossMarginBuffer.toNat +
      (marketAt c k).rewardAccrued.toNat + (marketAt c k).bankruptcyBuffer.toNat else 0 := by
  by_cases e : dex = dx
  · subst e
    exact (ite_eq_left h).trans (ite_eq_left rfl).symm
  · refine ((ite_eq_right fun m => e (h.2.2.2.symm.trans m.2.2.2)).trans (ite_eq_right fun p => ?_)).trans
      (ite_eq_right e).symm
    exact absurd (h.2.1.symm.trans p.2.1) (by decide)

/-- What a portfolio records, for its own dex and for any other. -/
theorem owedBy_portfolio {dx : Pubkey} (h : PortfolioOf c pid dex k) : owedBy c pid dx k =
    if dex = dx then (portfolioAt c k).capital.toNat + (portfolioAt c k).totalLockedMm.toNat else 0 := by
  refine (ite_eq_right fun m => absurd (h.2.1.symm.trans m.2.1) (by decide)).trans ?_
  by_cases e : dex = dx
  · subst e
    exact (ite_eq_left h).trans (ite_eq_left rfl).symm
  · exact (ite_eq_right fun p => e (h.2.2.2.symm.trans p.2.2.2)).trans (ite_eq_right e).symm

/-- The same account records the same. -/
theorem owedBy_same (h : c'.acctOrEmpty k = c.acctOrEmpty k) : owedBy c' pid dex k = owedBy c pid dex k := by
  have m : MarketOf c' pid dex k ↔ MarketOf c pid dex k := by unfold MarketOf marketAt; rw [h]
  have p : PortfolioOf c' pid dex k ↔ PortfolioOf c pid dex k := by unfold PortfolioOf portfolioAt; rw [h]
  simp only [owedBy, m, p, marketAt, portfolioAt, h]

theorem sum_split {α : Type} (f : α → Nat) (p : α → Prop) [DecidablePred p] (l : List α) :
    (l.map f).sum = ((l.filter p).map f).sum + ((l.filter (¬ p ·)).map f).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => by_cases hx : p x <;> simp_all <;> omega

theorem sum_sub {α : Type} [DecidableEq α] (f : α → Nat) {l : List α} (hl : l.Nodup) : ∀ {r : List α},
    (∀ x ∈ l, x ∈ r) → (l.map f).sum ≤ (r.map f).sum := by
  induction l with
  | nil => intros; exact Nat.zero_le _
  | cons x l ih =>
    intro r hr
    obtain ⟨hx, hl⟩ := List.nodup_cons.mp hl
    have h := ih hl (r := r.erase x) fun y hy =>
      (List.mem_erase_of_ne fun e : y = x => hx (e ▸ hy)).mpr (hr y (List.mem_cons_of_mem _ hy))
    have := ((List.perm_cons_erase (hr x List.mem_cons_self)).map f).sum_nat
    simp only [List.map_cons, List.sum_cons] at *
    omega

/-- A balanced instruction keeps the vault backed. -/
theorem balanced_keeps {mine : List Pubkey} (hn : mine.Nodup) (h : MoneyBooked pid dex vault mine c c')
    (b : VaultCovers c pid dex vault) : VaultCovers c' pid dex vault := by
  intro ks hk
  have rest : (ks.filter (¬ · ∈ mine)).map (owedBy c' pid dex) =
      (ks.filter (¬ · ∈ mine)).map (owedBy c pid dex) :=
    List.map_congr_left fun k hk => h.2 k (by simpa using (List.mem_filter.mp hk).2)
  have all := b (mine ++ ks.filter (¬ · ∈ mine)) (List.nodup_append.mpr ⟨hn, hk.filter _, fun x hx y hy e =>
    absurd (e ▸ hx) (by simpa using (List.mem_filter.mp hy).2)⟩)
  have own := sum_sub (owedBy c' pid dex) (hk.filter (· ∈ mine)) (r := mine)
    fun x hx => by simpa using (List.mem_filter.mp hx).2
  have cut := sum_split (owedBy c' pid dex) (· ∈ mine) ks
  have e := h.1
  simp only [owedByAll, List.map_append, List.sum_append] at *
  rw [rest] at cut
  omega

end Booked
end Percolator.Core.Proofs
