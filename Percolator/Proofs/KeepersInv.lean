import Percolator.Proofs.KeepersStep

/-! # What holds after any run of refreshes from one chain -/
set_option autoImplicit false

namespace Percolator.Proofs.Keepers
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.Core Percolator.Core.Audit
open Percolator.Core.Audit.Positions Percolator.Audit.Keepers
open Percolator.Core.Audit.PortfolioText (Call resultOf)
open Percolator.Core.Proofs.Words Percolator.Core.Proofs.PortfolioThen

/-! ### Sums over places -/

theorem over_add (q : Nat → Bool) (f g : Nat → Nat) (l : List Nat) :
    over q (fun i => f i + g i) l = over q f l + over q g l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [over_cons, over_cons, over_cons, ih]
    split <;> omega

theorem over_le {q : Nat → Bool} {f g : Nat → Nat} {l : List Nat} (h : ∀ i ∈ l, q i = true → f i ≤ g i) :
    over q f l ≤ over q g l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    rw [over_cons, over_cons]
    have := ih fun i m => h i (List.mem_cons_of_mem _ m)
    split
    · have := h a List.mem_cons_self ‹_›
      omega
    · omega

theorem over_none {q : Nat → Bool} {f : Nat → Nat} {l : List Nat} (h : ∀ i ∈ l, q i = true → f i = 0) :
    over q f l = 0 := by
  unfold over
  refine List.sum_eq_zero_iff_forall_eq_nat.mpr fun x member => ?_
  obtain ⟨i, mi, rfl⟩ := List.mem_map.mp member
  split
  · exact h i mi ‹_›
  · rfl

/-- A sum over a filtered list of places. -/
theorem over_filter {α : Type} (g : Nat → α) (p : α → Bool) (f : α → Nat) (l : List Nat) :
    (((l.map g).filter p).map f).sum = over (fun i => p (g i)) (fun i => f (g i)) l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.filter_cons, over_cons, ← ih]
    split <;> simp

/-! ### Sums over the chain where the run began -/

attribute [local irreducible] positionIn

theorem held_one (c : Chain) (p k : Pubkey) (f : Rec.Leg → Nat) :
    (((positions c p).filter (·.market = k)).map f).sum =
      over (inMarket c p k) (fun j => f (slot c p j)) (List.range 8) := by
  unfold positions
  rw [List.filter_filter, over_filter]
  refine over_congr fun j _ => ?_
  have : (decide ((positionIn (c.acctOrEmpty p).data j).market = k) &&
      decide ((positionIn (c.acctOrEmpty p).data j).active ≠ 0)) = inMarket c p k j := by
    unfold inMarket slot
    rw [Bool.and_comm, ← Bool.decide_and]
  rw [this]
  rfl

theorem total_nil (c : Chain) (k : Pubkey) (f : Pubkey → Nat → Nat) : total c k [] f = 0 := rfl

theorem total_cons (c : Chain) (k p : Pubkey) (S : List Pubkey) (f : Pubkey → Nat → Nat) :
    total c k (p :: S) f = over (inMarket c p k) (f p) (List.range 8) + total c k S f := by
  unfold total
  rw [List.map_cons, List.sum_cons]

theorem held_total (c : Chain) (ps : List Pubkey) (k : Pubkey) (f : Rec.Leg → Nat) :
    heldIn c ps k f = total c k ps (fun p j => f (slot c p j)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [total_cons, ← held_one, ← ih]
    unfold heldIn
    rw [List.map_cons, List.sum_cons]

theorem total_add (c : Chain) (k : Pubkey) (S : List Pubkey) (f g : Pubkey → Nat → Nat) :
    total c k S (fun p j => f p j + g p j) = total c k S f + total c k S g := by
  induction S with
  | nil => rfl
  | cons a S ih =>
    rw [total_cons, total_cons, total_cons, ih, over_add]
    omega

theorem total_le {c : Chain} {k : Pubkey} {S : List Pubkey} {f g : Pubkey → Nat → Nat}
    (h : ∀ p ∈ S, ∀ j < 8, inMarket c p k j = true → f p j ≤ g p j) : total c k S f ≤ total c k S g := by
  induction S with
  | nil => exact Nat.le_refl _
  | cons a S ih =>
    rw [total_cons, total_cons]
    refine Nat.add_le_add (over_le fun j m => h a List.mem_cons_self j (List.mem_range.mp m)) ?_
    exact ih fun p m => h p (List.mem_cons_of_mem _ m)

theorem total_congr {c : Chain} {k : Pubkey} {S : List Pubkey} {f g : Pubkey → Nat → Nat}
    (h : ∀ p ∈ S, ∀ j < 8, inMarket c p k j = true → f p j = g p j) : total c k S f = total c k S g :=
  Nat.le_antisymm (total_le fun p m j lt i => Nat.le_of_eq (h p m j lt i))
    (total_le fun p m j lt i => Nat.le_of_eq (h p m j lt i).symm)

theorem total_perm (c : Chain) (k : Pubkey) {S T : List Pubkey} (h : S.Perm T) (f : Pubkey → Nat → Nat) :
    total c k S f = total c k T f := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [total_cons, total_cons, ih]
  | swap a b l =>
    rw [total_cons, total_cons, total_cons, total_cons]
    omega
  | trans _ _ a b => exact a.trans b

/-! ### The four words of a market that a refresh writes -/

/-- Byte `i` of a market is none of the money words. -/
def Off (i : Nat) : Prop := ∀ o ∈ [Rec.Market.realizedPoolOff.toNat, Rec.Market.crossMarginBufferOff.toNat,
  Rec.Market.totalPosPnlOff.toNat, Rec.Market.crossMarginLentOff.toNat], i + 1 ≤ o ∨ o + 8 ≤ i

theorem money_ext {a b : ByteArray} (size : a.size = b.size) (off : ∀ i, Off i → byteArrayRead a i = byteArrayRead b i)
    (cash : (Rec.Market.readBytes a).realizedPool = (Rec.Market.readBytes b).realizedPool)
    (crossMarginBuffer : (Rec.Market.readBytes a).crossMarginBuffer = (Rec.Market.readBytes b).crossMarginBuffer)
    (owed : (Rec.Market.readBytes a).totalPosPnl = (Rec.Market.readBytes b).totalPosPnl)
    (lent : (Rec.Market.readBytes a).crossMarginLent = (Rec.Market.readBytes b).crossMarginLent) : a = b := by
  refine bytes_eq size fun i _ => ?_
  have word (o : Nat) (h : byteArrayReadU64 a o = byteArrayReadU64 b o) (lo : o ≤ i) (hi : i < o + 8) :
      byteArrayRead a i = byteArrayRead b i := by
    have := same_u64 h (i - o) (by omega)
    rwa [show o + (i - o) = i by omega] at this
  by_cases x : Off i
  · exact off i x
  unfold Off at x
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at x
  by_cases h1 : Rec.Market.realizedPoolOff.toNat ≤ i ∧ i < Rec.Market.realizedPoolOff.toNat + 8
  · exact word _ cash h1.1 h1.2
  by_cases h2 : Rec.Market.crossMarginBufferOff.toNat ≤ i ∧ i < Rec.Market.crossMarginBufferOff.toNat + 8
  · exact word _ crossMarginBuffer h2.1 h2.2
  by_cases h3 : Rec.Market.totalPosPnlOff.toNat ≤ i ∧ i < Rec.Market.totalPosPnlOff.toNat + 8
  · exact word _ owed h3.1 h3.2
  by_cases h4 : Rec.Market.crossMarginLentOff.toNat ≤ i ∧ i < Rec.Market.crossMarginLentOff.toNat + 8
  · exact word _ lent h4.1 h4.2
  exact absurd ⟨by omega, by omega, by omega, by omega⟩ x

/-! ### The invariant -/

/-- What all the taken places of `p` lack of their margin after their losses. -/
def lacksAll (c : Chain) (p : Pubkey) : Nat := all c p (lacks c p)
/-- The unpaid gain of a place was paid this much. -/
def paidSoFar (c d : Chain) (p : Pubkey) (j : Nat) : Nat := gain c p j - unpaid d p j

/-- The free money of `p` before the locks are filled: what was free, what no position needs any more, the gains paid
so far, less the debts. -/
def spare (c d : Chain) (p : Pubkey) : Nat := (portfolioAt c p).capital.toNat +
  all c p (fun j => left c p j - kept c p j + paidSoFar c d p j) - all c p (debt c p)

/-- A place of a refreshed portfolio. -/
def slotAfter (c d : Chain) (p : Pubkey) (j : Nat) : Rec.Leg :=
  if (slot c p j).side = SIDE_FLAT ∧ unpaid d p j = 0 then noPosition else
    { slot c p j with
      entryK := if (slot c p j).side = SIDE_FLAT then (slot c p j).entryK
        else index (place c p j) (slot c p j).side
      posPnl := (slot d p j).posPnl
      cachedMm := UInt64.ofNat (mm (slot c p j) (place c p j))
      cachedIm := UInt64.ofNat (im (slot c p j) (place c p j))
      lockedMm := UInt64.ofNat (kept c p j + filled c p (spare c d p) j) }

/-- A portfolio that was refreshed at least once. -/
structure Refreshed (pid dex : Pubkey) (c d : Chain) (p : Pubkey) : Prop where
  isP : PortfolioOf d pid dex p
  header : OnlySums (portfolioAt c p) (portfolioAt d p)
  le : ∀ j < 8, (slot c p j).active ≠ 0 → unpaid d p j ≤ gain c p j
  inactive : ∀ j < 8, (slot c p j).active ≠ 0 → (place c p j).status ≠ STATUS_ACTIVE → unpaid d p j = gain c p j
  slots : ∀ j < 8, slot d p j = if (slot c p j).active ≠ 0 then slotAfter c d p j else slot c p j
  fits : ∀ j < 8, (slot c p j).active ≠ 0 →
    mm (slot c p j) (place c p j) < 2 ^ 64 ∧ im (slot c p j) (place c p j) < 2 ^ 64
  covered : all c p (debt c p) ≤ (portfolioAt c p).capital.toNat +
    all c p (fun j => left c p j - kept c p j + paidSoFar c d p j)
  capital : (portfolioAt d p).capital.toNat = spare c d p - lacksAll c p
  locked : (portfolioAt d p).totalLockedMm.toNat = over (fun j => decide ((slot d p j).active ≠ 0))
    (fun j => (slot d p j).lockedMm.toNat) (List.range 8)
  totalMm : (portfolioAt d p).totalMm.toNat = over (fun j => decide ((slot d p j).active ≠ 0))
    (fun j => (slot d p j).cachedMm.toNat) (List.range 8)
  totalIm : (portfolioAt d p).totalIm.toNat = over (fun j => decide ((slot d p j).active ≠ 0))
    (fun j => (slot d p j).cachedIm.toNat) (List.range 8)

/-- The money of a market that no portfolio of `S` is, after the portfolios `S` were refreshed. -/
structure Money (pid dex : Pubkey) (c d : Chain) (S : List Pubkey) (k : Pubkey) : Prop where
  only : OnlyMoneyMoved (marketAt c k) (marketAt d k)
  crossMarginBacked : (marketAt d k).crossMarginBuffer.toNat + (marketAt d k).crossMarginLent.toNat =
    (marketAt c k).crossMarginBuffer.toNat + (marketAt c k).crossMarginLent.toNat
  cash : (marketAt d k).realizedPool.toNat + (marketAt c k).crossMarginLent.toNat + total c k S (paidSoFar c d) =
    (marketAt c k).realizedPool.toNat + total c k S (loss c) + (marketAt d k).crossMarginLent.toNat
  owed : (marketAt d k).totalPosPnl.toNat + total c k S (unpaid c) =
    (marketAt c k).totalPosPnl.toNat + total c k S (unpaid d)
  lending : MarketOf c pid dex k → (marketAt d k).realizedPool = 0 ∨ (marketAt d k).crossMarginLent = 0

structure Inv (pid dex : Pubkey) (c d : Chain) (S : List Pubkey) : Prop where
  nodup : S.Nodup
  started : ∀ p ∈ S, PortfolioOf c pid dex p
  frame : ∀ k, { d.acctOrEmpty k with data := (c.acctOrEmpty k).data } = c.acctOrEmpty k
  other : ∀ k ∉ S, (∀ p ∈ S, ∀ j < 8, inMarket c p k j = false) → (d.acctOrEmpty k).data = (c.acctOrEmpty k).data
  size : ∀ k ∉ S, (d.acctOrEmpty k).data.size = (c.acctOrEmpty k).data.size
  off : ∀ k ∉ S, ∀ i, Off i → byteArrayRead (d.acctOrEmpty k).data i = byteArrayRead (c.acctOrEmpty k).data i
  money : ∀ k ∉ S, Money pid dex c d S k
  port : ∀ p ∈ S, Refreshed pid dex c d p

end Percolator.Proofs.Keepers
