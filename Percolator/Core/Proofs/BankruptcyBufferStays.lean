import Percolator.Core.Impl.PotPayout
import Percolator.Core.Proofs.Position
import Percolator.Core.Audit.Positions
import Percolator.Core.Audit.ExactCounts

/-! # The bankruptcy buffer rule of one call

What the program's `bankruptcyBufferStays` asks is the page's `bankruptcyBufferAsks`, and one call keeps every floor of
it. -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.BankruptcyBufferStays
open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslArith Percolator Percolator.Core.Impl
open Percolator.Core.Audit Percolator.Core.Audit.Positions

theorem rule_iff (v : PotPayout.Seen) (m : Rec.Market) (rest : UInt64) (price : v.backing.mark = m.markPrice)
    (long : v.backing.longs = m.oiLong) (short : v.backing.shorts = m.oiShort)
    (share : v.backing.stayBps = m.minBankruptcyBufferBps) (cleared : v.backing.uncleared = decide (Uncleared m))
    (less : rest.toNat < m.bankruptcyBuffer.toNat) :
    (PotPayout.bankruptcyBufferStays v rest).eval = .ok () ↔
        bankruptcyBufferAsks m ≤ rest.toNat ∧ openWorth m ≤ most := by
  have larger : (Settle.greatest m.oiLong m.oiShort).toNat = max m.oiLong.toNat m.oiShort.toNat := by
    unfold Settle.greatest
    simp only [UInt64.le_iff_toNat_le]
    split <;> omega
  have value (q : UInt64) : (mulDivCeil (Settle.greatest m.oiLong m.oiShort) m.markPrice POS_SCALE).eval = .ok q ↔
      q.toNat = openWorth m := by
    rw [mulDivCeil_iff (by decide), larger]
    rfl
  have part (w q : UInt64) : (bpsCeil w m.minBankruptcyBufferBps).eval = .ok q ↔
      q.toNat = Audit.divUp (w.toNat * m.minBankruptcyBufferBps.toNat) BPS_DEN.toNat := by
    rw [bpsCeil, mulDivCeil_iff (by decide), show BPS_SCALE.toNat = BPS_DEN.toNat from rfl]
  have test {b : Bool} {e : UInt64} : (Query.Scalar.require b e).eval = .ok () ↔ b = true :=
    by
    rw [Query.Scalar.eval_require]
    cases b <;> simp
  simp only [PotPayout.bankruptcyBufferStays, Settle.shareOfValue, price, long, short, share, cleared,
    Query.Scalar.eval_ok_bind, value, part, test, decide_eq_true_eq, decide_eq_false_iff_not]
  unfold bankruptcyBufferAsks most
  by_cases held : Uncleared m
  · rw [ite_eq_left held]
    exact ⟨fun ⟨_, no, _⟩ => absurd held no, fun h => by omega⟩
  rw [ite_eq_right held]
  constructor
  · rintro ⟨_, -, need, ⟨w, hw, hn⟩, le⟩
    rw [hw] at hn
    have := w.toNat_lt
    have := UInt64.le_iff_toNat_le.mp le
    omega
  · rintro ⟨le, fits⟩
    have hw : (UInt64.ofNat (openWorth m)).toNat = openWorth m := UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
    have hn : (UInt64.ofNat (Audit.divUp (openWorth m * m.minBankruptcyBufferBps.toNat) BPS_DEN.toNat)).toNat =
        Audit.divUp (openWorth m * m.minBankruptcyBufferBps.toNat) BPS_DEN.toNat :=
      UInt64.toNat_ofNat_of_lt' (by have := rest.toNat_lt; unfold UInt64.size; omega)
    exact ⟨(), held, _, ⟨_, hw, by rw [hn, hw]⟩, UInt64.le_iff_toNat_le.mpr (by omega)⟩

private theorem sum_zero : ∀ {l : List Nat}, (∀ n ∈ l, n = 0) → l.sum = 0
  | [], _ => rfl
  | a :: l, all => by
    rw [List.sum_cons, all a (List.mem_cons_self ..), sum_zero fun n m => all n (List.mem_cons_of_mem _ m)]

private theorem of_sum_zero : ∀ {l : List Nat}, l.sum = 0 → ∀ n ∈ l, n = 0
  | a :: l, z, n, m => by
    rw [List.sum_cons] at z
    rcases List.mem_cons.mp m with rfl | m
    · omega
    · exact of_sum_zero (l := l) (by omega) n m

/-- No position open, no contract open, so nothing is asked: in every state with exact counts and within the limits.
    Every state that the program made is one (`Exact.reached_exact_of`, `reached_sane`). -/
theorem nothing_asked {c : Chain} {pid dex k : Pubkey} (sane : Sane c pid dex)
    (exact_ : Percolator.Core.Audit.Exact.ExactCounts c pid dex) (is : MarketOf c pid dex k)
    (closed : (marketAt c k).activeLegs = 0) : bankruptcyBufferAsks (marketAt c k) = 0 := by
  obtain ⟨⟨ps, -, -, -, counted⟩, -⟩ := exact_
  obtain ⟨long, short, legs, -⟩ := counted k is
  have none (side : UInt8) (open_ : SIDE_FLAT ≠ side) : heldIn c ps k (units side) = 0 := by
    have z : heldIn c ps k (fun l => if l.side = SIDE_FLAT then 0 else 1) = 0 := by rw [legs, closed]; rfl
    unfold heldIn at z ⊢
    refine sum_zero fun n m => ?_
    obtain ⟨p, mem, rfl⟩ := List.mem_map.mp m
    refine sum_zero fun n m => ?_
    obtain ⟨l, has, rfl⟩ := List.mem_map.mp m
    have flat := of_sum_zero (of_sum_zero z _ (List.mem_map.mpr ⟨p, mem, rfl⟩)) _ (List.mem_map.mpr ⟨l, has, rfl⟩)
    have flat : l.side = SIDE_FLAT := Decidable.byContradiction fun h => by simp [h] at flat
    exact ite_eq_right (flat ▸ open_)
  have limits := (sane.2.2.1 k is).1
  obtain ⟨-, -, -, oiLong, oiShort, -⟩ := limits
  have rawLong : (marketAt c k).rawBasisLong.toNat = 0 := long.symm.trans (none SIDE_LONG (by decide))
  have rawShort : (marketAt c k).rawBasisShort.toNat = 0 := short.symm.trans (none SIDE_SHORT (by decide))
  have a : (marketAt c k).oiLong.toNat = 0 := by have := UInt64.le_iff_toNat_le.mp oiLong; omega
  have b : (marketAt c k).oiShort.toNat = 0 := by have := UInt64.le_iff_toNat_le.mp oiShort; omega
  have cleared : ¬ Uncleared (marketAt c k) := by
    have l : (marketAt c k).rawBasisLong = 0 := UInt64.toNat_inj.mp rawLong
    have s : (marketAt c k).rawBasisShort = 0 := UInt64.toNat_inj.mp rawShort
    simp [Uncleared, l, s]
  simp [bankruptcyBufferAsks, cleared, openWorth, a, b, Audit.divUp]

/-- One call. `b`, `b'`: the bankruptcy buffer before and after, `a`, `a'`: what the positions ask. A call takes `paid`
    for broke positions, or nothing. If it takes something of its own, what is left is at least what they ask. -/
theorem floor_kept {b b' a a' paid low : Nat} (before : low ≤ a) (_after : low ≤ a')
    (call : b ≤ b' + paid ∨ a ≤ b') : min b low ≤ b' + paid := by omega

theorem floor_chain {b b' b'' low paid more : Nat} (first : min b low ≤ b' + paid)
    (second : min b' low ≤ b'' + more) : min b low ≤ b'' + (paid + more) := by omega

end Percolator.Core.Proofs.BankruptcyBufferStays
