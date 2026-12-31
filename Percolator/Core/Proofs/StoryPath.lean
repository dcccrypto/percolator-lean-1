import Percolator.Core.Proofs.StoryOthers
import Percolator.Core.Proofs.StoryRest
import Percolator.Core.Proofs.StorySecond

/-!
# One history of Core: all of it, from a chain where Core owns nothing

`all` is the whole way. Before every step every loss in both markets still fits (`Headline.LossesFit`), so the way is one for the
sentence about lent cross-margin buffer too.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Story

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Headline (LossesFit)

/-! ### Who has a portfolio -/

/-- Every account of the program with the size of a portfolio is one of the three. -/
def OnlyThree (w : World) : Prop :=
  ∀ a ∈ allAccounts w, a.owner = program → a.data.size = 904 → a.key ∈ [ann, bob, cleo]

theorem who_of {w : World} (three : OnlyThree w) {p : Pubkey} (is : PortfolioOf (chain w) program dex p) :
    ∃ who : Who, p = who.place := by
  have in_ : p ∈ keys := by
    refine Decidable.byContradiction fun no => ?_
    have owner := is.1
    rw [empty no] at owner
    exact absurd owner (show Pubkey.zero ≠ program by decide)
  obtain ⟨a, member, rfl⟩ := exists_of (w := w) in_
  have at_ := holds member
  have := three a member (at_ ▸ is.1) (at_ ▸ is.2.1)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with h | h | h
  · exact ⟨.one, h⟩
  · exact ⟨.two, h⟩
  · exact ⟨.three, h⟩

/-- Every loss still fits, in both markets. -/
def Fits (c : Chain) : Prop := LossesFit c program dex market ∧ LossesFit c program dex second

/-- A position of at most this size (10,000 units) never loses more than one booking takes, at whatever price. -/
theorem fits_tiny {c : Chain} {k : Pubkey}
    (tiny : ∀ p, PortfolioOf c program dex p → ∀ l ∈ Headline.sided c p, l.market = k →
      l.rawBasis.toNat ≤ POS_SCALE.toNat * K_SCALE.toNat) : LossesFit c program dex k := by
  intro p is l member there
  have small := tiny p is l member there
  have scale : POS_SCALE.toNat * K_SCALE.toNat = 10000000000 := by decide
  have most_ : Impl.Settle.most.toNat = 18446744073709551615 := by decide
  have cast : (POS_SCALE.toNat : Int) * (K_SCALE.toNat : Int) = 10000000000 := by decide
  rw [scale] at small
  rw [most_, cast]
  have entry := l.entryK.toNat_lt
  refine Int.le_ediv_of_mul_le (by decide) ?_
  have step : (l.rawBasis.toNat : Int) * (-(18446744073709551615 : Int)) ≤
      (l.rawBasis.toNat : Int) * (((index (marketAt c k) l.side).toNat : Int) - l.entryK.toNat) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _)
  omega

/-- No position has lost more than one booking can take. -/
theorem fits_of {w : World} (three : OnlyThree w) {m : Rec.Market} (market_ : marketAt (chain w) market = m)
    (legs : Who → List Rec.Leg) (are : ∀ who : Who, positions (chain w) who.place = legs who)
    (small : ∀ who, ∀ l ∈ legs who, (l.market = market → -(Impl.Settle.most.toNat : Int) ≤ (l.rawBasis.toNat : Int) *
      ((index m l.side).toNat - l.entryK.toNat) / (POS_SCALE.toNat * K_SCALE.toNat)) ∧
      l.rawBasis.toNat ≤ POS_SCALE.toNat * K_SCALE.toNat) :
    Fits (chain w) := by
  have here : ∀ p, PortfolioOf (chain w) program dex p → ∀ l ∈ Headline.sided (chain w) p, ∃ who, l ∈ legs who := by
    intro p is l member
    obtain ⟨who, rfl⟩ := who_of three is
    have member := (List.mem_filter.mp member).1
    rw [are who] at member
    exact ⟨who, member⟩
  refine ⟨fun p is l member there => ?_, fits_tiny fun p is l member _ => ?_⟩
  · obtain ⟨who, inside⟩ := here p is l member
    rw [market_]
    exact (small who l inside).1 there
  · obtain ⟨who, inside⟩ := here p is l member
    exact (small who l inside).2

theorem fits_empty {w : World} (three : OnlyThree w) (none_ : ∀ who : Who, positions (chain w) who.place = []) :
    Fits (chain w) :=
  fits_of three rfl (fun _ => []) none_ fun _ _ member => absurd member List.not_mem_nil

instance (w : World) : Decidable (OnlyThree w) := by
  unfold OnlyThree
  infer_instance

/-! ### Nobody has a position before the trade -/

/-- Nothing stands in the eight places. -/
def Free (b : Body) : Prop := ((List.range 8).map (positionIn b.data)).filter (·.active ≠ 0) = []

theorem free_all {w : World} (one : Free w.ann) (two : Free w.bob) (three : Free w.cleo) (who : Who) :
    positions (chain w) who.place = [] := by
  rw [positions_of]
  cases who
  · exact one
  · exact two
  · exact three

theorem free_nothing : Free nothingYet.ann := by
  unfold Free
  decide +kernel
theorem free_blank : Free blank.ann := by
  unfold Free
  looked_up
theorem free_ann : Free withAnn.ann := by
  unfold Free
  looked_up
theorem free_bob : Free withBob.bob := by
  unfold Free
  looked_up
theorem free_cleo : Free withCleo.cleo := by
  unfold Free
  looked_up
theorem free_annPaid : Free annPaid.ann := by
  unfold Free
  looked_up
theorem free_bobPaid : Free bobPaid.bob := by
  unfold Free
  looked_up
theorem free_cleoPaid : Free cleoPaid.cleo := by
  unfold Free
  looked_up

/-! ### Ways -/

/-- What one step of the history is: an instruction, and before it every loss still fits. -/
def Good (a : Chain) (e : TxEntry) (b : Chain) : Prop := Fits a ∧ EntryStep dep a e b

/-- A history leads from one stage to another. -/
def Way (w w' : World) : Prop := ∃ es, HistoryPath Good (chain w) es (chain w')

theorem path_append {R : Chain → TxEntry → Chain → Prop} {a b c : Chain} {es fs : List TxEntry}
    (first : HistoryPath R a es b) (then_ : HistoryPath R b fs c) : HistoryPath R a (es ++ fs) c := by
  induction first with
  | nil _ => exact then_
  | entry step _ ih => exact .entry step (ih then_)
  | reap _ ih => exact .reap (ih then_)
  | time slot accts _ ih => exact .time slot accts (ih then_)

theorem path_mono {R S : Chain → TxEntry → Chain → Prop} (le : ∀ a e b, R a e b → S a e b) {a b : Chain}
    {es : List TxEntry} (path : HistoryPath R a es b) : HistoryPath S a es b := by
  induction path with
  | nil c => exact .nil c
  | entry step _ ih => exact .entry (le _ _ _ step) ih
  | reap _ ih => exact .reap ih
  | time slot accts _ ih => exact .time slot accts ih

variable {a b c : World}

theorem Way.trans (first : Way a b) (then_ : Way b c) : Way a c :=
  let ⟨_, h⟩ := first
  let ⟨_, k⟩ := then_
  ⟨_, path_append h k⟩

theorem Way.step {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} (rest : Way a b)
    (fit : Fits (chain b)) (step : Leads b metas sg ix c) : Way a c :=
  let ⟨_, is⟩ := step
  rest.trans ⟨_, .entry ⟨fit, is⟩ (.nil _)⟩

/-- An instruction of another program. -/
theorem Way.by_ {p : Pubkey} (rest : Way a b) (fit : Fits (chain b))
    (step : EntryStep dep (chain b) (.other p) (chain c)) : Way a c :=
  rest.trans ⟨_, .entry ⟨fit, step⟩ (.nil _)⟩

theorem Way.wait (rest : Way a b) (slot : b.slot.toNat ≤ c.slot.toNat) (same : allAccounts c = allAccounts b) :
    Way a c := by
  have accts : (chain c).accts = (chain b).accts := by
    unfold chain WitnessAuto.mkChain
    rw [same]
  exact rest.trans ⟨_, .time (c' := chain c) slot accts (.nil _)⟩

/-! ### The first step: the System program gives Core seven accounts -/

theorem all_zero (size : Nat) : (words size []).data.all (· = 0) = true := by
  refine Array.all_eq_true.mpr fun i inside => decide_eq_true ?_
  have less : i < size := by simpa [words, ByteArray.size] using inside
  change (List.map _ (List.range size))[i]'(by simpa using less) = 0
  rw [List.getElem_map]
  exact congrArg UInt8.ofNat (Nat.zero_shiftRight _)

theorem given : EntryStep dep (chain nothingYet) (.other systemProgId) (chain blank) := by
  refine turn_seven.stranger dep _ (by decide) (by decide) rfl ?_
  have new (size : Nat) (k : Pubkey) (old : Body) (is : old.owner = systemProgId) :
      May systemProgId (old.at_ k) ((⟨program, 10000000, words size []⟩ : Body).at_ k) :=
    ⟨rfl, .inl is, fun _ => .inr (all_zero size)⟩
  simp only [List.forall_mem_cons]
  exact ⟨new 80 _ _ rfl, new 80 _ _ rfl, new Rec.Market.size.toNat _ _ rfl, new Rec.Market.size.toNat _ _ rfl,
      new 904 _ _ rfl, new 904 _ _ rfl,
    new 904 _ _ rfl, fun _ no => absurd no List.not_mem_nil⟩

theorem owns_nothing (k : Pubkey) : ((chain nothingYet).acctOrEmpty k).owner ≠ program := by
  by_cases in_ : k ∈ keys
  · obtain ⟨x, member, rfl⟩ := exists_of (w := nothingYet) in_
    rw [holds member]
    revert x
    decide +kernel
  · rw [empty in_]
    exact show Pubkey.zero ≠ program by decide

theorem starts_new : StartsNew program (chain nothingYet) := by
  refine ⟨owns_nothing, fun k a found => ?_⟩
  by_cases in_ : k ∈ keys
  · obtain ⟨x, member, rfl⟩ := exists_of (w := nothingYet) in_
    have alive : ∀ y ∈ allAccounts nothingYet, y.lamports ≠ 0 := by decide +kernel
    rw [← Option.some.inj ((accts_of member).symm.trans found)]
    exact alive x member
  · exact nomatch (nothing in_).symm.trans found

/-! ### The way -/

theorem way_blank : Way nothingYet blank :=
  ⟨_, .entry ⟨fits_empty (by decide +kernel) (free_all free_nothing free_nothing free_nothing), given⟩ (.nil _)⟩

theorem way_withDex : Way nothingYet withDex :=
  way_blank.step (fits_empty (by decide +kernel) (free_all free_blank free_blank free_blank)) to_withDex
theorem way_withBoth : Way nothingYet withBoth :=
  way_withDex.step (fits_empty (by decide +kernel) (free_all free_blank free_blank free_blank)) to_withBoth
theorem way_withMarket : Way nothingYet withMarket :=
  way_withBoth.step (fits_empty (by decide +kernel) (free_all free_blank free_blank free_blank)) to_withMarket
theorem way_withAnn : Way withMarket withAnn :=
  Way.step ⟨_, .nil _⟩ (fits_empty (by decide +kernel) (free_all free_blank free_blank free_blank)) to_withAnn
theorem way_withBob : Way withMarket withBob :=
  way_withAnn.step (fits_empty (by decide +kernel) (free_all free_ann free_blank free_blank)) to_withBob
theorem way_withCleo : Way withMarket withCleo :=
  way_withBob.step (fits_empty (by decide +kernel) (free_all free_ann free_bob free_blank)) to_withCleo
theorem way_annPaid : Way withMarket annPaid :=
  way_withCleo.step (fits_empty (by decide +kernel) (free_all free_ann free_bob free_cleo)) to_annPaid
theorem way_bobPaid : Way withMarket bobPaid :=
  way_annPaid.step (fits_empty (by decide +kernel) (free_all free_annPaid free_bob free_cleo)) to_bobPaid
theorem way_cleoPaid : Way withMarket cleoPaid :=
  way_bobPaid.step (fits_empty (by decide +kernel) (free_all free_annPaid free_bobPaid free_cleo)) to_cleoPaid
theorem way_receiptsBlank : Way withMarket receiptsBlank :=
  way_cleoPaid.by_ (fits_empty (by decide +kernel) (free_all free_annPaid free_bobPaid free_cleoPaid))
    (to_receiptsBlank dep (by decide))
theorem way_crossMarginBufferMarked : Way withMarket crossMarginBufferMarked :=
  way_receiptsBlank.by_ (fits_empty (by decide +kernel) (free_all free_annPaid free_bobPaid free_cleoPaid))
    to_crossMarginBufferMarked
theorem way_crossMarginBufferMade : Way withMarket crossMarginBufferMade :=
  way_crossMarginBufferMarked.by_ (fits_empty (by decide +kernel) (free_all free_annPaid free_bobPaid free_cleoPaid))
    to_crossMarginBufferMade
theorem way_bankruptcyBufferMarked : Way withMarket bankruptcyBufferMarked :=
  way_crossMarginBufferMade.by_ (fits_empty (by decide +kernel) (free_all free_annPaid free_bobPaid free_cleoPaid))
    to_bankruptcyBufferMarked
theorem way_bankruptcyBufferMade : Way withMarket bankruptcyBufferMade :=
  way_bankruptcyBufferMarked.by_ (fits_empty (by decide +kernel) (free_all free_annPaid free_bobPaid free_cleoPaid))
    to_bankruptcyBufferMade
theorem way_crossMarginBufferShared : Way withMarket crossMarginBufferShared :=
  way_bankruptcyBufferMade.by_ (fits_empty (by decide +kernel) (free_all free_annPaid free_bobPaid free_cleoPaid))
    to_crossMarginBufferShared
theorem way_crossMarginBacked : Way withMarket crossMarginBacked :=
  way_crossMarginBufferShared.step (fits_empty (by decide +kernel) (free_all free_annPaid free_bobPaid free_cleoPaid))
    to_crossMarginBacked
theorem way_bankruptcyBufferShared : Way withMarket bankruptcyBufferShared :=
  way_crossMarginBacked.by_ (fits_empty (by decide +kernel) (free_all free_annPaid free_bobPaid free_cleoPaid))
    to_bankruptcyBufferShared
theorem way_bankruptcyBacked : Way withMarket bankruptcyBacked :=
  way_bankruptcyBufferShared.step (fits_empty (by decide +kernel) (free_all free_annPaid free_bobPaid free_cleoPaid))
    to_bankruptcyBacked
theorem way_nextSlot : Way withMarket nextSlot := way_bankruptcyBacked.wait (by decide) rfl
theorem way_priced : Way withMarket priced :=
  way_nextSlot.step (fits_empty (by decide +kernel) (free_all free_annPaid free_bobPaid free_cleoPaid)) to_priced
theorem way_traded : Way withMarket traded :=
  way_priced.step (fits_empty (by decide +kernel) (free_all free_annPaid free_bobPaid free_cleoPaid)) to_traded

/-- The positions of the three. -/
def legsOf (x y z : List Rec.Leg) : Who → List Rec.Leg
  | .one => x
  | .two => y
  | .three => z

theorem three_are {w : World} {x y z : List Rec.Leg} (h1 : positions (chain w) ann = x)
    (h2 : positions (chain w) bob = y) (h3 : positions (chain w) cleo = z) (who : Who) :
    positions (chain w) who.place = legsOf x y z who := by
  cases who
  · exact h1
  · exact h2
  · exact h3

theorem no_cleo {w : World} (same : w.cleo = cleoPaid.cleo) : positions (chain w) cleo = [] := by
  refine (positions_of w .three).trans ?_
  change ((List.range 8).map (positionIn w.cleo.data)).filter (·.active ≠ 0) = []
  rw [same]
  exact free_cleoPaid

/-- All three, one after the other. -/
macro "each" : tactic => `(tactic| (
  intro who
  cases who
  all_goals decide +kernel))

theorem fits_between : Fits (chain between) :=
  fits_of (by decide +kernel) ((market_of between).trans ((market_of traded).symm.trans traded_market))
    (legsOf [annHeld] [bobHeld] []) (three_are
      ((same_positions (w := between) (w' := traded) .one (show between.ann = traded.ann from rfl)).trans traded_ann)
      ((same_positions (w := between) (w' := traded) .two (show between.bob = traded.bob from rfl)).trans traded_bob)
      (no_cleo rfl)) (by each)
theorem fits_later : Fits (chain later) :=
  fits_of (by decide +kernel) ((market_of later).trans ((market_of nudged).symm.trans nudged_market))
    (legsOf [annHeld] [bobHeld] []) (three_are
      ((same_positions (w := later) (w' := traded) .one (show later.ann = traded.ann from rfl)).trans traded_ann)
      ((same_positions (w := later) (w' := traded) .two (show later.bob = traded.bob from rfl)).trans traded_bob)
      (no_cleo rfl)) (by each)
theorem fits_moved : Fits (chain moved) :=
  fits_of (by decide +kernel) moved_market (legsOf [annHeld] [bobHeld] [])
    (three_are moved_ann moved_bob (no_cleo rfl)) (by each)
theorem fits_annFresh : Fits (chain annFresh) :=
  fits_of (by decide +kernel) annFresh_market (legsOf [annSettled] [bobHeld] [])
    (three_are annFresh_ann annFresh_bob (no_cleo rfl)) (by each)
theorem fits_bobFresh : Fits (chain bobFresh) :=
  fits_of (by decide +kernel) bobFresh_market (legsOf [annSettled] [bobSettled] [])
    (three_are bobFresh_ann bobFresh_bob (no_cleo rfl)) (by each)
theorem fits_taken : Fits (chain taken) :=
  fits_of (by decide +kernel) taken_market (legsOf [annSettled] [bobLess] [cleoHeld])
    (three_are taken_ann taken_bob taken_cleo) (by each)
theorem fits_helped : Fits (chain helped) :=
  fits_of (by decide +kernel) (helped_market.trans taken_market) (legsOf [annSettled] [bobLess] [cleoHeld])
    (three_are helped_ann helped_bob helped_cleo) (by each)

theorem fits_annOut : Fits (chain annOut) :=
  fits_of (by decide +kernel) (still_market rfl) (legsOf [annSettled] [bobLess] [cleoHeld])
    (three_are annOut_ann annOut_bob annOut_cleo) (by each)

/-- As Ann holds it now, before she trades in the second market. -/
theorem fits_as_out {w : World} (three : OnlyThree w) (m : w.market = annOut.market) (a : w.ann = annOut.ann)
    (b : w.bob = annOut.bob) (c : w.cleo = annOut.cleo) : Fits (chain w) :=
  fits_of three (still_market m) (legsOf [annSettled] [bobLess] [cleoHeld])
    (three_are ((same_positions (w := w) (w' := annOut) .one a).trans annOut_ann)
      ((same_positions (w := w) (w' := annOut) .two b).trans annOut_bob)
      ((same_positions (w := w) (w' := annOut) .three c).trans annOut_cleo)) (by each)

/-- After the trade in the second market nobody's positions change. -/
theorem last_positions {w : World} (a : w.ann = crossed.ann) (b : w.bob = crossed.bob) (c : w.cleo = crossed.cleo)
    (who : Who) : positions (chain w) who.place = legsOf [annSettled, annSecond] [bobLess] [cleoHeld, cleoSecond] who :=
  three_are ((same_positions (w := w) (w' := crossed) .one a).trans crossed_ann)
    ((same_positions (w := w) (w' := crossed) .two b).trans crossed_bob)
    ((same_positions (w := w) (w' := crossed) .three c).trans crossed_cleo) who

theorem fits_idle : Fits (chain idle) :=
  fits_of (by decide +kernel) (still_market rfl) _ (last_positions rfl rfl rfl) (by each)
theorem fits_silent : Fits (chain silent) :=
  fits_of (by decide +kernel) ((market_of silent).trans ((market_of risen).symm.trans risen_market)) _
    (last_positions rfl rfl rfl) (by each)

theorem way_between : Way withMarket between := way_traded.wait (by decide) rfl
theorem way_nudged : Way withMarket nudged := way_between.step fits_between to_nudged
theorem way_later : Way withMarket later := way_nudged.wait (by decide) rfl
theorem way_moved : Way withMarket moved := way_later.step fits_later to_moved
theorem way_annFresh : Way withMarket annFresh := way_moved.step fits_moved to_annFresh
theorem way_bobFresh : Way withMarket bobFresh := way_annFresh.step fits_annFresh to_bobFresh
theorem way_taken : Way withMarket taken := way_bobFresh.step fits_bobFresh to_taken
theorem way_helped : Way withMarket helped := way_taken.step fits_taken to_helped
theorem way_annOut : Way withMarket annOut := way_helped.step fits_helped to_annOut
theorem way_withSecond : Way withMarket withSecond := way_annOut.step fits_annOut to_withSecond
theorem way_soon : Way withMarket soon := way_withSecond.wait (by decide) rfl
theorem way_bothPriced : Way withMarket bothPriced :=
  way_soon.step (fits_as_out (by decide +kernel) rfl rfl rfl rfl) to_bothPriced
theorem way_crossed : Way withMarket crossed :=
  way_bothPriced.step (fits_as_out (by decide +kernel) rfl rfl rfl rfl) to_crossed
theorem way_idle : Way withMarket idle := way_crossed.wait (by decide) rfl
theorem way_risen : Way withMarket risen := way_idle.step fits_idle to_risen
theorem way_silent : Way withMarket silent := way_risen.wait (by decide) rfl
theorem way_old : Way withMarket old := way_silent.step fits_silent to_old

/-- **The whole history.** -/
theorem all : Way nothingYet old := way_withMarket.trans way_old

/-- Every stage is one that the program can reach. -/
theorem reached {w : World} (way : Way nothingYet w) : Reached Percolator.Core.program dep (chain w) :=
  let ⟨_, path⟩ := way
  ⟨rfl, show program ≠ systemProgId by decide, _, _, starts_new, path_mono (fun _ _ _ good => good.2) path⟩

theorem reached_in_full {w : World} (way : Way nothingYet w) :
    Headline.ReachedWithLossesInFull dep dex market (chain w) :=
  let ⟨_, path⟩ := way
  ⟨rfl, show program ≠ systemProgId by decide, _, _, starts_new,
    path_mono (fun _ _ _ good => ⟨good.1.1, good.2⟩) path⟩

theorem reached_in_full_second {w : World} (way : Way nothingYet w) :
    Headline.ReachedWithLossesInFull dep dex second (chain w) :=
  let ⟨_, path⟩ := way
  ⟨rfl, show program ≠ systemProgId by decide, _, _, starts_new,
    path_mono (fun _ _ _ good => ⟨good.1.2, good.2⟩) path⟩

end Percolator.Core.Proofs.Story

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Story."
