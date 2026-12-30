import Percolator.LimitBook.Impl.Fill
import Percolator.Matchers.Audit.LimitBookTerms

/-!
# The fill that closes the whole position

`cutTo` changes only `remaining`, and with it nothing is left of an order "only reduce" when the position is closed.
-/
set_option autoImplicit false

namespace Percolator.LimitBook
open LeanSVM LeanSVM.Verify Percolator

section
variable (r : Order) (qty held : UInt64)

@[simp] theorem cut_active : (cutTo r qty held).active = r.active := rfl
@[simp] theorem cut_kind : (cutTo r qty held).kind = r.kind := rfl
@[simp] theorem cut_buys : (cutTo r qty held).buys = r.buys := rfl
@[simp] theorem cut_flags : (cutTo r qty held).flags = r.flags := rfl
@[simp] theorem cut_link : (cutTo r qty held).link = r.link := rfl
@[simp] theorem cut_market : (cutTo r qty held).market = r.market := rfl
@[simp] theorem cut_lastFill : (cutTo r qty held).lastFill = r.lastFill := rfl
@[simp] theorem cut_reserved1 : (cutTo r qty held).reserved1 = r.reserved1 := rfl
@[simp] theorem cut_reserved2 : (cutTo r qty held).reserved2 = r.reserved2 := rfl
@[simp] theorem cut_reserved3 : (cutTo r qty held).reserved3 = r.reserved3 := rfl

/-- The check of the program is the one of `cutTo`. -/
theorem closes_iff : (qty == held && (r.flags &&& REDUCE_ONLY) != 0) = true ↔
    r.flags &&& REDUCE_ONLY ≠ 0 ∧ qty = held := by
  rw [Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
  exact And.comm

theorem cut_open (stays : ¬(r.flags &&& REDUCE_ONLY ≠ 0 ∧ qty = held)) :
    (cutTo r qty held).remaining = r.remaining :=
  ite_eq_right fun c => stays ⟨c.1, c.2.1⟩

/-- After a fill that closes the position the order has what the fill took, or less. -/
theorem cut_whole (done : r.flags &&& REDUCE_ONLY ≠ 0 ∧ qty = held) : (cutTo r qty held).remaining ≤ qty := by
  change (if _ then qty else r.remaining) ≤ qty
  split
  · exact UInt64.le_refl _
  · next no => exact UInt64.not_lt.mp fun less => no ⟨done.1, done.2, less⟩

variable {r qty}

theorem cut_low (small : qty ≤ capOf r) : qty ≤ r.remaining := by
  unfold capOf at small
  split at small
  · split at small
    · next le => exact UInt64.le_trans small le
    · exact small
  · exact small

theorem cut_enough (low : qty ≤ r.remaining) : qty ≤ (cutTo r qty held).remaining := by
  change qty ≤ (if _ then qty else r.remaining)
  split
  · exact UInt64.le_refl _
  · exact low

theorem cut_cap (small : qty ≤ capOf r) :
    (if qty ≤ capOf (cutTo r qty held) then qty else capOf (cutTo r qty held)) = qty := by
  have low := cut_enough held (cut_low small)
  refine ite_eq_left ?_
  unfold capOf at small ⊢
  rw [cut_kind, show (cutTo r qty held).trigger = r.trigger from rfl]
  split
  · next twap =>
    rw [ite_eq_left twap] at small
    split
    · split at small
      · exact small
      · next no => exact UInt64.le_trans small (UInt64.le_of_lt (UInt64.not_le.mp no))
    · exact low
  · exact low

theorem cut_left (small : qty ≤ capOf r) : (cutTo r qty held).remaining - qty =
    if (qty == held && (r.flags &&& REDUCE_ONLY) != 0) = true then 0 else r.remaining - qty := by
  by_cases done : r.flags &&& REDUCE_ONLY ≠ 0 ∧ qty = held
  · rw [ite_eq_left ((closes_iff r qty held).mpr done),
      UInt64.le_antisymm (cut_whole r qty held done) (cut_enough held (cut_low small))]
    exact UInt64.sub_self _
  · rw [ite_eq_right fun c => done ((closes_iff r qty held).mp c), cut_open r qty held done]

variable (r qty)

theorem cut_rest : (cutTo r qty held).remaining -
      (if qty ≤ (cutTo r qty held).remaining then qty else (cutTo r qty held).remaining) =
    if (qty == held && (r.flags &&& REDUCE_ONLY) != 0) = true then 0
      else r.remaining - (if qty ≤ r.remaining then qty else r.remaining) := by
  by_cases done : r.flags &&& REDUCE_ONLY ≠ 0 ∧ qty = held
  · rw [ite_eq_left ((closes_iff r qty held).mpr done)]
    have most := cut_whole r qty held done
    split
    · next le => rw [UInt64.le_antisymm most le]; exact UInt64.sub_self _
    · exact UInt64.sub_self _
  · rw [ite_eq_right fun c => done ((closes_iff r qty held).mp c), cut_open r qty held done]

end

/-! ### The promise's `shrunk` -/

open Percolator.LimitBook.Audit

theorem shrunk_self (s : Orders) (i : Nat) (q held : UInt64) : shrunk s i q held i = cutTo (s i) q held :=
  ite_eq_left (.inl rfl)

/-- `shrunk` changes at most what is left of an order. -/
theorem shrunk_cases (s : Orders) (i : Nat) (q held : UInt64) (n : Nat) :
    shrunk s i q held n = s n ∨ shrunk s i q held n = cutTo (s n) q held := by
  unfold shrunk
  dsimp only
  split
  · exact .inr rfl
  · exact .inl rfl

/-- Without the mark "only reduce" it changes nothing. -/
theorem shrunk_off (s : Orders) (i : Nat) (q held : UInt64)
    (plain : ∀ k, k = i ∨ (k = (s i).link.toNat ∧ k < 8) → (s k).flags &&& REDUCE_ONLY = 0) :
    shrunk s i q held = s := by
  funext k
  unfold shrunk
  dsimp only
  split
  · next is =>
    have no : ¬((s k).flags &&& REDUCE_ONLY ≠ 0 ∧ q = held ∧ q < (s k).remaining) := fun c =>
      c.1 (plain k (is.imp_right fun ⟨eq, low, _⟩ => ⟨eq, eq ▸ low⟩))
    unfold closed
    rw [ite_eq_right no]
  · rfl

end Percolator.LimitBook
