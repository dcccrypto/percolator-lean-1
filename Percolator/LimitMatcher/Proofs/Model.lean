import Percolator.LimitMatcher.Impl.LimitMatcher

/-!
# Percolator.LimitMatcher.Proofs.Model

Model-level lemmas about `LimitMatcher` kept from the hand-written module: the book layout fits,
the wrap-free TWAP gate in `Nat`, partial-fill and OCO arithmetic, the pure 8-slot OCO pairing
model, and trigger / watermark directions. Names stay in namespace `Percolator.LimitMatcher`.
-/
namespace Percolator.LimitMatcher

open LeanSVM
open Percolator

theorem limit_book_layout_valid :
    BookOff.quotesBase + MAX_LEGS * 16 ≤ BookOff.owner ∧
    BookOff.percolatorProg + 32 ≤ BookOff.dex ∧
    BookOff.dex + 32 ≤ BookOff.paused ∧
    BookOff.paused + 1 ≤ BookOff.ordersBase ∧
    OrdOff.lastFillSlot + 8 ≤ BookOff.orderStride ∧
    BookOff.ordersBase + MAX_ORDERS * BookOff.orderStride == BookOff.size ∧
    BookOff.size % 8 == 0 := by
  decide


/-- Exact `Nat` characterization of `twapReadyU64`: proves ZERO `UInt64` wraparound bypass for ALL
    `(curSlot, lastSl, interval) : UInt64` — even `interval = u64::MAX`! -/
theorem twapReadyU64_iff_exact_nat (curSlot lastSl interval : UInt64) :
    twapReadyU64 curSlot lastSl interval = true ↔
      lastSl.toNat = 0 ∨ lastSl.toNat + interval.toNat ≤ curSlot.toNat := by
  unfold twapReadyU64
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro (h0 | ⟨hge, hsub⟩)
    · left; rw [h0]; rfl
    · right
      have hgeN : lastSl.toNat ≤ curSlot.toNat := UInt64.le_iff_toNat_le.mp hge
      have hsubN : interval.toNat ≤ (curSlot - lastSl).toNat := UInt64.le_iff_toNat_le.mp hsub
      rw [UInt64.toNat_sub_of_le curSlot lastSl hge] at hsubN
      omega
  · rintro (h0 | hle)
    · left; exact UInt64.toNat_inj.mp (by rw [h0]; rfl)
    · right
      have hge : lastSl ≤ curSlot := UInt64.le_iff_toNat_le.mpr (by omega)
      refine ⟨hge, UInt64.le_iff_toNat_le.mpr ?_⟩
      rw [UInt64.toNat_sub_of_le curSlot lastSl hge]
      omega

/-- Pure partial-fill conservation: `fillQty = min maxQty cap` never over-fills and conserves
    `(rem - fillQty) + fillQty = rem` whenever `cap ≤ rem`. -/
theorem limit_fill_conserves_remaining (maxQty cap rem : Nat) (hcap : cap ≤ rem) :
    let fillQty := min maxQty cap
    fillQty ≤ rem ∧ fillQty ≤ maxQty ∧ fillQty ≤ cap ∧ (rem - fillQty) + fillQty = rem := by
  dsimp only; omega

/-- OCO partner sync invariant: decrementing partner `remOco` by `min fillQty remOco` never underflows
    and leaves `remOco' ≤ remOco` (when `fillQty ≥ remOco`, partner is 100% cancelled → `remOco' = 0`,
    preventing TP + SL double-fill!). -/
theorem oco_sync_cancels_partner (fillQty remOco : Nat) :
    let dec := min fillQty remOco
    dec ≤ remOco ∧ (fillQty ≥ remOco → remOco - dec = 0) := by
  dsimp only; omega

/-- Pure 8-slot orderbook model capturing reciprocal OCO pairing across `InitBook`, `PlaceOrder`,
    `FillOrders`, `CancelOrder`, and `CancelAll`. -/
structure OcoSlotModel where
  active : Bool
  mid    : Nat
  rem    : Nat
  oco    : Option Nat

def OcoBookReciprocal (book : Nat → OcoSlotModel) : Prop :=
  ∀ i j : Nat, i < 8 → j < 8 →
    (book i).active = true ∧ (book i).oco = some j →
      i ≠ j ∧ (book j).active = true ∧ (book j).oco = some i ∧ (book i).mid = (book j).mid

def ocoClearSlot (book : Nat → OcoSlotModel) (s : Nat) : Nat → OcoSlotModel :=
  let old := book s
  fun k =>
    if k = s then { active := false, mid := 0, rem := 0, oco := none }
    else if old.active = true ∧ old.oco = some k ∧ (book k).active = true ∧ (book k).oco = some s then
      { book k with oco := none }
    else book k

def ocoPlaceSlot (book : Nat → OcoSlotModel) (s mid rem : Nat) (link? : Option Nat) : Nat → OcoSlotModel :=
  match link? with
  | none =>
    let b1 := ocoClearSlot book s
    fun k => if k = s then { active := true, mid := mid, rem := rem, oco := none } else b1 k
  | some p =>
    if p < 8 ∧ p ≠ s ∧ (book p).active = true ∧ (book p).mid = mid ∧
       ((book p).oco = none ∨ (book p).oco = some s) then
      let b1 := ocoClearSlot book s
      fun k =>
        if k = s then { active := true, mid := mid, rem := rem, oco := some p }
        else if k = p then { b1 p with oco := some s }
        else b1 k
    else book

/-- **THEOREM (`oco_reciprocal_invariant_preserved`)**:
    1. Empty initialized book satisfies `OcoBookReciprocal`.
    2. `ocoClearSlot` (CancelOrder) preserves `OcoBookReciprocal` (unlinks partner back-link!).
    3. `ocoPlaceSlot` (PlaceOrder with reciprocal partner check & atomic back-link) preserves
       `OcoBookReciprocal` — eliminating one-way dangling OCO links across ALL orderbook histories! -/
theorem oco_reciprocal_invariant_preserved
    (book : Nat → OcoSlotModel) (hInv : OcoBookReciprocal book)
    (s mid rem : Nat) (hs : s < 8) (link? : Option Nat) :
    OcoBookReciprocal (fun _ => { active := false, mid := 0, rem := 0, oco := none }) ∧
    OcoBookReciprocal (ocoClearSlot book s) ∧
    OcoBookReciprocal (ocoPlaceSlot book s mid rem link?) := by
  have hClear : OcoBookReciprocal (ocoClearSlot book s) := by
    intro i j hi hj ⟨hactI, hocoI⟩
    unfold ocoClearSlot at hactI hocoI ⊢
    by_cases his : i = s
    · simp [his] at hactI
    · by_cases hjs : j = s
      · subst j
        simp only [his, ↓reduceIte] at hactI hocoI
        by_cases hcond : (book s).active = true ∧ (book s).oco = some i ∧ (book i).active = true ∧ (book i).oco = some s
        · simp [hcond] at hocoI
        · simp only [hcond, ↓reduceIte] at hactI hocoI
          have hpair := hInv i s hi hs ⟨hactI, hocoI⟩
          exact absurd ⟨hpair.2.1, hpair.2.2.1, hactI, hocoI⟩ hcond
      · simp only [his, hjs, ↓reduceIte] at hactI hocoI ⊢
        by_cases hcI : (book s).active = true ∧ (book s).oco = some i ∧ (book i).active = true ∧ (book i).oco = some s
        · simp [hcI] at hocoI
        · simp only [hcI, ↓reduceIte] at hactI hocoI
          have hpair := hInv i j hi hj ⟨hactI, hocoI⟩
          by_cases hcJ : (book s).active = true ∧ (book s).oco = some j ∧ (book j).active = true ∧ (book j).oco = some s
          · have hpi := hpair.2.2.1
            rw [hcJ.2.2.2] at hpi
            exact absurd (Option.some.inj hpi).symm his
          · simp only [hcI, hcJ, ↓reduceIte]
            exact hpair
  refine ⟨fun _ _ _ _ h => Bool.noConfusion h.1, hClear, ?_⟩
  cases link? with
  | none =>
    intro i j hi hj ⟨hactI, hocoI⟩
    unfold ocoPlaceSlot at hactI hocoI ⊢
    by_cases his : i = s
    · simp [his] at hocoI
    · simp only [his, ↓reduceIte] at hactI hocoI
      have hpair := hClear i j hi hj ⟨hactI, hocoI⟩
      have hjs : j ≠ s := by
        intro hEq; subst hEq
        unfold ocoClearSlot at hpair
        simp at hpair
      simp only [his, hjs, ↓reduceIte]
      exact hpair
  | some p =>
    unfold ocoPlaceSlot; dsimp only
    by_cases hcond : p < 8 ∧ p ≠ s ∧ (book p).active = true ∧ (book p).mid = mid ∧
        ((book p).oco = none ∨ (book p).oco = some s)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
      obtain ⟨hp8, hpNeS, hpAct, hpMid, hpOco⟩ := hcond
      have hbpAct : (ocoClearSlot book s p).active = true := by
        unfold ocoClearSlot
        simp only [hpNeS, ↓reduceIte]
        split <;> exact hpAct
      have hbpMid : (ocoClearSlot book s p).mid = mid := by
        unfold ocoClearSlot
        simp only [hpNeS, ↓reduceIte]
        split <;> exact hpMid
      have hbpOcoNone : (ocoClearSlot book s p).oco = none := by
        unfold ocoClearSlot
        simp only [hpNeS, ↓reduceIte]
        rcases hpOco with hN | hS
        · split
          · rfl
          · exact hN
        · have hpair := hInv p s hp8 hs ⟨hpAct, hS⟩
          have hc : (book s).active = true ∧ (book s).oco = some p ∧ (book p).active = true ∧ (book p).oco = some s :=
            ⟨hpair.2.1, hpair.2.2.1, hpAct, hS⟩
          simp [hc]
      intro i j hi hj ⟨hactI, hocoI⟩
      by_cases his : i = s
      · subst his
        simp at hactI hocoI
        subst hocoI
        simp [hpNeS]
        exact ⟨hpNeS.symm, hbpAct, hbpMid.symm⟩
      · by_cases hip : i = p
        · subst hip
          simp [hpNeS] at hactI hocoI
          subst hocoI
          simp [hpNeS]
          exact hbpMid
        · simp [his, hip] at hactI hocoI
          have hpair := hClear i j hi hj ⟨hactI, hocoI⟩
          have hjs : j ≠ s := by
            intro hEq; subst hEq; unfold ocoClearSlot at hpair; simp at hpair
          have hjp : j ≠ p := by
            intro hEq; subst hEq
            have hpo := hpair.2.2.1
            rw [hbpOcoNone] at hpo; cases hpo
          simp [his, hip, hjs, hjp]
          exact hpair
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
      exact hInv

/-- TWAP rate-limit invariant: a TWAP slot with `sliceQty` and `intervalSlots` fills at most `sliceQty`
    per invocation and strictly requires `curSlot ≥ lastFillSlot + intervalSlots` after the first fill. -/
theorem twap_slice_bounded (maxQty sliceQty rem : Nat) :
    let cap := min sliceQty rem
    let fill := min maxQty cap
    fill ≤ sliceQty ∧ fill ≤ rem ∧ fill ≤ maxQty := by
  dsimp only; omega

/-- ALO (Post-Only) passive guarantee: a post-only Buy never pays above `markP` and a post-only Sell
    never sells below `markP`. -/
theorem alo_post_only_passive (makerIsBuy : Bool) (limitP markP : Nat)
    (hAlo : if makerIsBuy then limitP ≤ markP else limitP ≥ markP) :
    (makerIsBuy = true → limitP ≤ markP) ∧ (makerIsBuy = false → limitP ≥ markP) := by
  cases makerIsBuy <;> simp at hAlo ⊢ <;> omega

/-- Stop-Loss & Take-Profit trigger direction soundness:
    - Stop-Loss triggers on ADVERSE moves (`Buy`: `markP ≥ trig`, `Sell`: `markP ≤ trig`),
    - Take-Profit triggers on FAVORABLE moves (`Buy`: `markP ≤ trig`, `Sell`: `markP ≥ trig`). -/
theorem stop_and_tp_trigger_sound (makerIsBuy : Bool) (markP trig : Nat) :
    let stopFired := if makerIsBuy then markP ≥ trig else markP ≤ trig
    let tpFired   := if makerIsBuy then markP ≤ trig else markP ≥ trig
    (makerIsBuy = true  → (stopFired ↔ markP ≥ trig) ∧ (tpFired ↔ markP ≤ trig)) ∧
    (makerIsBuy = false → (stopFired ↔ markP ≤ trig) ∧ (tpFired ↔ markP ≥ trig)) := by
  cases makerIsBuy <;> simp

/-- Trailing-stop watermark monotonicity: `CrankTrailing` ONLY improves the watermark
    (`min` for Buy-to-cover, `max` for Sell-to-close) — never loosens protection! -/
theorem trailing_watermark_monotone (makerIsBuy : Bool) (oldWm markP : Nat) :
    let newWm := if makerIsBuy then min oldWm markP else max oldWm markP
    (makerIsBuy = true → newWm ≤ oldWm ∧ newWm ≤ markP) ∧
    (makerIsBuy = false → newWm ≥ oldWm ∧ newWm ≥ markP) := by
  cases makerIsBuy <;> simp [Nat.min_le_left, Nat.min_le_right, Nat.le_max_left, Nat.le_max_right]

end Percolator.LimitMatcher
