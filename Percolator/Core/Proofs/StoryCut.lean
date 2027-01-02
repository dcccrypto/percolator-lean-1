import Percolator.Core.Proofs.BooksClose
import Percolator.Core.Proofs.RowTables
import Percolator.Core.Proofs.StoryCrashEnd

/-!
# The crash again, and this time the winner waits

As in `StoryCrash` the price rises to 1.713822, but nobody refreshes Ann before Bob is closed. Bob's 609 and the 100 of
the bankruptcy buffer go to the pool, 4.822 are missing, and the market winds down. So no cross-margin buffer is lent to
Ann: she is owed 713.822, and when the market is resolved she is paid 709. The 4.822 between them are Bob's unpaid debt.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Story

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Books

/-! ### The stages -/

/-- The market from now on: its price stays, and it winds down since slot 1022. -/
def cutMarket (status : Nat) (rest : List (Nat × Nat)) : Body := marketWith 1 status ([(280, 1713822), (288, 1022),
  (296, 2 ^ 62), (304, 2 ^ 62 + 17138220000), (312, 2 ^ 62 - 17138220000), (368, 1600000000), (400, 2000000),
  (440, 1001), (456, 1022)] ++ rest)

/-- Op 12 on Bob. -/
def shut : World := { top with
  market := cutMarket 1 [(320, 1000000000), (336, 1000000000), (352, 1), (360, 709000000)]
  bob := broken.bob }
/-- Op 10 on Ann: she is owed 713.822. -/
def told : World := { shut with
  market := cutMarket 1 [(320, 1000000000), (336, 1000000000), (352, 1), (360, 709000000), (376, 713822000)]
  ann := portfolioOf 21 [(104, 142089000), (112, 856911000), (120, 856911000), (128, 1028293200), (136, 257), (144, 1),
    (152, 18), (184, 1000000000), (192, 2 ^ 62 + 17138220000), (200, 713822000), (208, 856911000), (216, 1028293200),
    (224, 856911000)] }
/-- Op 13: her position is closed, and her gain waits. -/
def waiting : World := { told with
  market := cutMarket 1 [(360, 709000000), (376, 713822000)]
  ann := portfolioOf 21 [(104, 999000000), (136, 1), (144, 1), (152, 18), (192, 2 ^ 62 + 17138220000),
    (200, 713822000)] }
/-- One slot later. -/
def dayAfter : World := { waiting with slot := 1023 }
/-- Op 16. -/
def shared_ : World := { dayAfter with
  market := cutMarket 2 [(360, 709000000), (376, 713822000), (408, 709000000), (416, 713822000)] }

theorem small_shut : Small shut := small_of (by decide +kernel)
theorem small_told : Small told := small_of (by decide +kernel)
theorem small_dayAfter : Small dayAfter := small_of (by decide +kernel)
theorem small_shared : Small shared_ := small_of (by decide +kernel)

/-! ### The calls -/

theorem shut_words : (Settling.walk .close).eval (seenBy .close top .two) top.slot = .ok [
    (market, [(360, 709000000), (368, 1600000000), (376, 0), (384, 0), (0, 1407374889195948877), (456, 1022), (392, 0),
      (352, 1), (328, 0), (344, 0), (320, 1000000000)]),
    (bob, [(192, 0), (200, 0), (208, 0), (216, 0), (224, 0), (136, 0), (144, 0), (152, 0), (160, 0), (168, 0),
      (176, 0), (184, 0), (192, 0), (200, 0), (208, 0), (216, 0), (224, 0),
      (0, 5625366096), (104, 0), (112, 0), (120, 0), (128, 0)])] :=
  (settle_pieces .close top .two (cash := 109000000) (s := ⟨109000000, 213822000, 0, 1022⟩)
    (s' := ⟨109000000, 213822000, 0, 1022⟩) (g := ⟨0, 213822000, 1, 1022⟩)
    (av := [(360, 709000000), (368, 1600000000), (376, 0), (384, 0), (0, 1407374889195948877), (456, 1022), (392, 0),
      (352, 1), (328, 0), (344, 0), (320, 1000000000)])
    (rv := [(56, 0), (64, 0), (72, 0), (80, 0), (88, 0), (0, 0), (8, 0), (16, 0), (24, 0), (32, 0), (40, 0), (48, 0),
      (56, 0), (64, 0), (72, 0), (80, 0), (88, 0)])
    (sums := [0, 0, 0])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (congrArg Except.ok (by decide +kernel))

theorem to_shut : Leads top (refreshMetas .two) [] (settleData .close) shut := by
  have p := put_bobFresh top shut.bob shut.market
  refine settle_step .close small_top .two [⟨market, top.market, shut.market⟩, ⟨bob, top.bob, shut.bob⟩] ?_
    (List.forall_mem_cons.mpr ⟨⟨market_in, rfl, rfl⟩,
      List.forall_mem_singleton.mpr ⟨of_in (w := top) .two, rfl, rfl⟩⟩) rfl p.1 p.2
  apply computed_is
  rw [settleOut_of _ _ _ shut_words]
  decide +kernel

theorem told_words : (Settling.walk .refresh).eval (seenBy .refresh shut .one) shut.slot = .ok [
    (market, [(360, 709000000), (368, 1600000000), (376, 713822000), (384, 0)]),
    (ann, [(192, 4611686035565607904), (200, 713822000), (208, 856911000), (216, 1028293200), (224, 856911000),
      (104, 142089000), (112, 856911000), (120, 856911000), (128, 1028293200)])] :=
  (settle_pieces .refresh shut .one (cash := 499000000) (s := ⟨499000000, 0, 0, 1022⟩)
    (s' := ⟨499000000, 0, 499000000, 1022⟩) (g := ⟨499000000, 0, 142089000, 1022⟩)
    (av := [(360, 709000000), (368, 1600000000), (376, 713822000), (384, 0)])
    (rv := [(56, 4611686035565607904), (64, 713822000), (72, 856911000), (80, 1028293200), (88, 856911000)])
    (sums := [856911000, 856911000, 1028293200])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
    (congrArg Except.ok (by decide +kernel))

theorem to_told : Leads shut (refreshMetas .one) [] (settleData .refresh) told := by
  have p := put_annFresh shut told.ann told.market
  refine settle_step .refresh small_shut .one [⟨market, shut.market, told.market⟩, ⟨ann, shut.ann, told.ann⟩] ?_
    (List.forall_mem_cons.mpr ⟨⟨market_in, rfl, rfl⟩,
      List.forall_mem_singleton.mpr ⟨of_in (w := shut) .one, rfl, rfl⟩⟩) rfl p.1 p.2
  apply computed_is
  rw [settleOut_of _ _ _ told_words]
  decide +kernel

macro "cut_read" : tactic => `(tactic| (
  simp only [dayAfter, waiting, told, shared_, cutMarket, marketWith, poolWords, List.cons_append, List.nil_append]
  rw [market_read, market_read]
  exact of_numbers (by decide +kernel)))

theorem to_waiting : Leads told clearMetas [] clearData waiting := by
  refine clear_step small_told waiting.market waiting.ann
    ⟨1, SIDE_LONG, 0, 0, 1, market, 1000000000, 4611686035565607904, 713822000, 856911000, 1028293200, 856911000⟩
    ⟨0, 0, 0, 999000000, 0, 0, 0⟩ ((way_top.goes.leads to_shut).leads to_told) (by decide +kernel)
    (by unfold DexOf; decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_
    ⟨by decide, rfl, rfl⟩ (by decide +kernel) (by decide +kernel) ⟨.inl (by decide +kernel), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    ?_ ?_ ⟨by decide +kernel, by decide +kernel⟩ ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)
    ⟨rfl, rfl, by decide⟩ ⟨rfl, rfl, by decide⟩
  · simp only [told]
    looked_up
  · simp only [waiting]
    looked_up
  rotate_right 2
  · cut_read
  · simp only [waiting, told]
    looked_up
  all_goals decide +kernel

theorem shared_ok : (endCall small_dayAfter).ok := by
  refine Resolve.resolve_works _ ⟨rfl, rfl, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decided

theorem to_shared : Leads dayAfter [⟨market, true⟩] [] ⟨⟨[IxOp.resolveMarket]⟩⟩ shared_ :=
  (end_step small_dayAfter shared_ok shared_.market (by cut_read) ⟨by decide +kernel, by decide +kernel⟩
    ⟨rfl, rfl, by decide⟩).2

/-- Op 17, on Ann's first place. -/
def claimCall : Resolve.ClaimCall :=
  call shared_ [⟨market, true⟩, ⟨ann, true⟩] [] ⟨⟨[IxOp.claimResolved, 0]⟩⟩ (Nat.le_refl 2) ⟨by decide, rfl⟩
    (setup small_shared (by decide) (show 2 ≤ _ by decide) (by decide +kernel))

theorem claim_ok : claimCall.ok := by
  refine Resolve.claim_works claimCall ⟨rfl, ?_, rfl, rfl, rfl, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decided

/-! ### The unpaid debts on the way -/

variable {a b : World} {X : Nat} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}

/-- A call that leaves `new` unpaid. -/
theorem owed_by (step : Leads a metas sg ix b) (fits : Fits (chain a)) (is : MarketOf (chain b) program dex market)
    (new : Nat) (is_ : newDebt market (chain a) (.ours metas sg ix []) = new)
    (rest : Unpaid dep dex market (chain a) X) : Unpaid dep dex market (chain b) (X + new) := by
  obtain ⟨_, step⟩ := step
  have next := rest.step fits.1 step
  rw [ite_eq_left (show MarketOf (chain b) dep.progId dex market from is)] at next
  exact is_ ▸ next

theorem owed_top : Unpaid dep dex market (chain top) 0 := by
  obtain ⟨X, way⟩ := (Books.everyHistoryHasItsDebts dep dex market _).mp (reached_in_full way_top)
  exact Books.noDebtWhileActive dep dex market _ X way (by decide +kernel) (by decide +kernel) ▸ way

theorem owed_dayAfter : Unpaid dep dex market (chain dayAfter) 4822000 := by
  have fits (w : World) (three : OnlyThree w) (small : SmallLegs w) := fits_small three small
  have a := owed_by to_shut (fits _ (by decide +kernel) (by decide +kernel)) (by decide +kernel) 4822000
    (by decide +kernel) owed_top
  have b := owed_by to_told (fits _ (by decide +kernel) (by decide +kernel)) (by decide +kernel) 0 (by decide +kernel) a
  have c := owed_by to_waiting (fits _ (by decide +kernel) (by decide +kernel)) (by decide +kernel) 0
    (by decide +kernel) b
  refine .time (c' := chain dayAfter) c (by decide +kernel) ?_
  unfold chain WitnessAuto.mkChain
  rw [show allAccounts dayAfter = allAccounts waiting from rfl]

theorem owed_shared : Unpaid dep dex market (chain shared_) 4822000 :=
  owed_by to_shared (fits_small (by decide +kernel) (by decide +kernel)) (by decide +kernel) 0 (by decide +kernel)
    owed_dayAfter

/-- **Ann is owed 713.822 and is paid 709. Bob's unpaid debt is 4.822**: all premises of the page, and both bounds of
    sentence 3 are reached. -/
theorem shownBooks : ∃ (dep : Deployment) (X : Nat),
    (∃ d : Resolve.ResolveCall, d.pid = dep.progId ∧ d.ok ∧ Unpaid dep d.mkt.before.dex d.mkt.key d.c X) ∧
    ∃ d : Resolve.ClaimCall, d.pid = dep.progId ∧ d.ok ∧ Unpaid dep d.mkt.before.dex d.mkt.key d.c X ∧
      X = 4822000 ∧ d.leg.posPnl = 713822000 ∧ d.pay = 709000000 := by
  have one : (endCall small_dayAfter).mkt.before.dex = dex := by
    rw [end_market small_dayAfter]
    decide +kernel
  have two : claimCall.mkt.before.dex = dex := by decide +kernel
  exact ⟨dep, 4822000, ⟨endCall small_dayAfter, rfl, shared_ok, one ▸ owed_dayAfter⟩, claimCall, rfl, claim_ok,
    two ▸ owed_shared, rfl, by decide +kernel, by decide +kernel⟩

end Percolator.Core.Proofs.Story

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Story."
