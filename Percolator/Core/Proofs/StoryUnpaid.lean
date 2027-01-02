import Percolator.Core.Proofs.BooksClose
import Percolator.Core.Proofs.StoryCrashEnd

/-!
# The crash, with its unpaid debts

The same steps as in `StoryCrashEnd`, which also shows that every loss fits before each of them. The market ends with 11
of its lent cross-margin buffer lost: the part of Bob's loss that neither he nor the bankruptcy buffer could pay.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Story

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions

/-- At most 10,000 coins in each position, at factor one. -/
def SmallLegs (w : World) : Prop := ∀ who ∈ [Who.one, .two, .three],
  ∀ l ∈ (List.range 8).map (positionIn (w.of who).data), l.side ≠ SIDE_FLAT →
    l.qty.toNat ≤ POS_SCALE.toNat * K_SCALE.toNat * PARTS.toNat ∧ l.factor = FACTOR_ONE ∧ l.entryK.toNat < 2 ^ 63
instance (w : World) : Decidable (SmallLegs w) := by
  unfold SmallLegs
  infer_instance

theorem fits_small {w : World} (three : OnlyThree w) (small : SmallLegs w) : Fits (chain w) := by
  have each : ∀ p, PortfolioOf (chain w) program dex p → ∀ l ∈ Headline.sided (chain w) p,
      l.qty.toNat ≤ POS_SCALE.toNat * K_SCALE.toNat * PARTS.toNat ∧ l.factor = FACTOR_ONE ∧
        l.entryK.toNat < 2 ^ 63 := fun p is l member => by
    obtain ⟨who, rfl⟩ := who_of three is
    obtain ⟨member, side⟩ := List.mem_filter.mp member
    rw [positions_of] at member
    exact small who (by cases who <;> simp) l (List.mem_filter.mp member).1 (of_decide_eq_true side)
  refine ⟨fits_tiny fun p is l member _ => each p is l member, fits_tiny fun p is l member _ => each p is l member,
    fun p is => ?_⟩
  obtain ⟨who, rfl⟩ := who_of three is
  cases who <;> simp [Who.place]

/-! ### Every loss fits before each call -/

private theorem fits_1 : Fits (chain (climbed 1012 1010 1080000)) := fits_small (by decide +kernel) (by decide +kernel)
private theorem fits_2 : Fits (chain (climbed 1014 1012 1166400)) := fits_small (by decide +kernel) (by decide +kernel)
private theorem fits_3 : Fits (chain (climbed 1016 1014 1259712)) := fits_small (by decide +kernel) (by decide +kernel)
private theorem fits_4 : Fits (chain (climbed 1018 1016 1360488)) := fits_small (by decide +kernel) (by decide +kernel)
private theorem fits_5 : Fits (chain (climbed 1020 1018 1469327)) := fits_small (by decide +kernel) (by decide +kernel)
private theorem fits_6 : Fits (chain (climbed 1022 1020 1586873)) := fits_small (by decide +kernel) (by decide +kernel)
private theorem fits_7 : Fits (chain (climbed 1023 1022 1713822)) := fits_small (by decide +kernel) (by decide +kernel)
private theorem fits_top : Fits (chain top) := fits_small (by decide +kernel) (by decide +kernel)
private theorem fits_lent : Fits (chain lent) := fits_small (by decide +kernel) (by decide +kernel)
private theorem fits_broken : Fits (chain broken) := fits_small (by decide +kernel) (by decide +kernel)

/-! ### The way -/

theorem way_sixth : Way nothingYet (climbed 1022 1020 1586873) := by
  have start : Way nothingYet (climbed 1010 1010 1080000) := first_is ▸ way_withMarket.trans way_moved
  have a := (start.wait (c := climbed 1012 1010 1080000) (by decide) rfl).step fits_1 to_second
  have b := (a.wait (c := climbed 1014 1012 1166400) (by decide) rfl).step fits_2 to_third
  have c := (b.wait (c := climbed 1016 1014 1259712) (by decide) rfl).step fits_3 to_fourth
  have d := (c.wait (c := climbed 1018 1016 1360488) (by decide) rfl).step fits_4 to_fifth
  have e := (d.wait (c := climbed 1020 1018 1469327) (by decide) rfl).step fits_5 to_sixth
  exact e.wait (c := climbed 1022 1020 1586873) (by decide) rfl

theorem way_top : Way nothingYet top :=
  ((way_sixth.step fits_6 to_top).wait (c := climbed 1023 1022 1713822) (by decide) rfl).step fits_7 to_last
theorem way_slotAfter : Way nothingYet slotAfter :=
  (((way_top.step fits_top to_lent).step fits_lent to_broken).step fits_broken to_cleared).wait (c := slotAfter)
    (by decide) rfl

/-- **The premises of sentence 2 of the books page hold in a market that loses 11 of its lent buffer.** -/
theorem shownBooks : ∃ (dep : Deployment) (d : Resolve.ResolveCall) (w : Rat) (cut : Bool) (X : Nat),
    d.pid = dep.progId ∧ d.ok ∧ Books.Unpaid dep d.mkt.before.dex d.mkt.key d.c w cut X ∧
    d.mkt.before.crossMarginLent = 11000000 := by
  obtain ⟨w, cut, history⟩ := history_market way_slotAfter
  obtain ⟨X, unpaid⟩ := (Books.everyHistoryHasItsDebts _ _ _ _ _ _).mp history
  have there : endCall.mkt.before.dex = dex := by decide +kernel
  exact ⟨dep, endCall, w, cut, X, rfl, end_ok, there ▸ unpaid, by decide +kernel⟩

end Percolator.Core.Proofs.Story

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Story."
