import Percolator.Matchers.Proofs.LimitBookSteps

/-! # Links stay mutual -/
set_option autoImplicit false

namespace Percolator.LimitBook.Proofs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedHandler Percolator Percolator.LimitBook Percolator.LimitBook.Audit

/-- A linked order names a different live order of the same market that names it back. -/
def Mutual (s : Orders) : Prop := ∀ i < 8, (s i).active ≠ 0 → (s i).link ≠ NONE →
  (s i).link.toNat < 8 ∧ (s i).link.toNat ≠ i ∧ (s (s i).link.toNat).active ≠ 0 ∧
  (s (s i).link.toNat).link.toNat = i ∧ (s (s i).link.toNat).market = (s i).market

/-- The three fields that links are about. -/
def SameLinks (o o' : Order) : Prop := o'.active = o.active ∧ o'.link = o.link ∧ o'.market = o.market

theorem mutual_same (s s' : Orders) (same : ∀ n < 8, SameLinks (s n) (s' n)) (mutual_ : Mutual s) : Mutual s' := by
  intro i small active linked
  obtain ⟨a, l, m⟩ := same i small
  obtain ⟨lt, apart, live, back, market⟩ := mutual_ i small (a ▸ active) (l ▸ linked)
  obtain ⟨a', l', m'⟩ := same _ lt
  rw [l]
  exact ⟨lt, apart, a'.symm ▸ live, l'.symm ▸ back, by rw [m', m]; exact market⟩

/-- Orders may lose their links, or go, if no order outside them links into them. -/
theorem mutual_drop (s s' : Orders) (gone : Nat → Prop) (closed : ∀ n < 8, ¬ gone n → (s n).active ≠ 0 →
      (s n).link ≠ NONE → ¬ gone (s n).link.toNat)
    (unlinked : ∀ n < 8, gone n → (s' n).active = 0 ∨ (s' n).link = NONE)
    (same : ∀ n < 8, ¬ gone n → SameLinks (s n) (s' n)) (mutual_ : Mutual s) : Mutual s' := by
  intro i small active linked
  by_cases out : gone i
  · rcases unlinked i small out with h | h
    · exact absurd h active
    · exact absurd h linked
  obtain ⟨a, l, m⟩ := same i small out
  obtain ⟨lt, apart, live, back, market⟩ := mutual_ i small (a ▸ active) (l ▸ linked)
  obtain ⟨a', l', m'⟩ := same _ lt (closed i small out (a ▸ active) (l ▸ linked))
  rw [l]
  exact ⟨lt, apart, a'.symm ▸ live, l'.symm ▸ back, by rw [m', m]; exact market⟩

/-- An order and the one it names, if it names one: no other order links to either. -/
theorem pair_closed (s : Orders) (mutual_ : Mutual s) (i : Nat) (small : i < 8) (live : (s i).active ≠ 0) :
    ∀ n < 8, ¬ (n = i ∨ ((s i).link ≠ NONE ∧ n = (s i).link.toNat)) → (s n).active ≠ 0 → (s n).link ≠ NONE →
      ¬ ((s n).link.toNat = i ∨ ((s i).link ≠ NONE ∧ (s n).link.toNat = (s i).link.toNat)) := by
  intro n hn out active linked into
  obtain ⟨-, -, alive, back, -⟩ := mutual_ n hn active linked
  rcases into with is | ⟨mine, is⟩
  · rw [is] at back
    have linkedI : (s i).link ≠ NONE := fun none => by
      rw [none] at back
      have : NONE.toNat = 255 := by decide
      omega
    exact out (.inr ⟨linkedI, back.symm⟩)
  · obtain ⟨-, -, -, back', -⟩ := mutual_ i small live mine
    rw [is] at back
    exact out (.inl (back.symm.trans back'))

theorem removed_mutual (s : Orders) (i : Nat) (small : i < 8) (mutual_ : Mutual s) : Mutual (removed s i) := by
  have none : NONE.toNat = 255 := by decide
  have at_i : ((removed s i) i).active = 0 := by
    unfold removed Audit.set
    dsimp only
    rw [ite_eq_left rfl]
    rfl
  cases found : linkedBack s i with
  | some j =>
    have facts := found
    unfold linkedBack at facts
    dsimp only at facts
    split at facts
    case isFalse => cases facts
    case isTrue c =>
    obtain ⟨live, lt, apart, liveJ, back⟩ := c
    cases facts
    refine mutual_drop s _ (fun n => n = i ∨ n = (s i).link.toNat) ?_ ?_ ?_ mutual_
    · intro n hn out active linked into
      obtain ⟨-, -, -, back', -⟩ := mutual_ n hn active linked
      rcases into with is | is
      · rw [is] at back'
        exact out (.inr back'.symm)
      · rw [is] at back'
        exact out (.inl (back'.symm.trans back))
    · intro n hn gone
      unfold removed Audit.set
      rw [found]
      dsimp only
      split
      · exact .inl rfl
      split
      · exact .inr rfl
      · next one two => exact absurd gone (not_or.mpr ⟨one, two⟩)
    · intro n hn out
      obtain ⟨one, two⟩ := not_or.mp out
      unfold removed Audit.set
      rw [found]
      dsimp only
      rw [ite_eq_right one, ite_eq_right two]
      exact ⟨rfl, rfl, rfl⟩
  | none =>
    refine mutual_drop s _ (fun n => n = i) ?_ ?_ ?_ mutual_
    · intro n hn out active linked into
      obtain ⟨-, apart, alive, back, -⟩ := mutual_ n hn active linked
      rw [into] at alive back
      have : linkedBack s i = some n := by
        unfold linkedBack
        dsimp only
        rw [ite_eq_left ⟨alive, back ▸ hn, back ▸ out, back.symm ▸ active, by rw [back]; exact into⟩, back]
      rw [found] at this
      cases this
    · intro n _ is
      subst is
      exact .inl at_i
    · intro n _ out
      unfold removed Audit.set
      rw [found]
      dsimp only
      rw [ite_eq_right out]
      exact ⟨rfl, rfl, rfl⟩

theorem filled_mutual (now : UInt64) (s : Orders) (i : Nat) (small : i < 8) (q : UInt64) (live : (s i).active ≠ 0)
    (mutual_ : Mutual s) : Mutual (Audit.filled now s i q) := by
  have none : NONE.toNat = 255 := by decide
  have closed := pair_closed s mutual_ i small live
  by_cases linked : (s i).link = NONE
  · refine mutual_drop s _ (fun n => n = i ∨ ((s i).link ≠ NONE ∧ n = (s i).link.toNat)) closed ?_ ?_ mutual_
    all_goals
      intro n _ which
      unfold Audit.filled Audit.set
      dsimp only
      rw [linked, none, ite_eq_right (show ¬ (255 < 8 ∧ _) from fun h => absurd h.1 (by decide))]
    · rcases which with is | ⟨other, -⟩
      · rw [ite_eq_left is]
        refine .inr ?_
        show (if _ then NONE else NONE) = NONE
        split <;> rfl
      · exact absurd linked other
    · rw [ite_eq_right (not_or.mp which).1]
      exact ⟨rfl, rfl, rfl⟩
  obtain ⟨lt, apart, liveJ, back, market⟩ := mutual_ i small live linked
  have partner : (s i).link.toNat < 8 ∧ (s i).link.toNat ≠ i ∧ (s (s i).link.toNat).active ≠ 0 ∧
      (s (s i).link.toNat).market = (s i).market := ⟨lt, apart, liveJ, market⟩
  unfold Audit.filled Audit.set
  dsimp only
  simp only [ite_eq_right apart, ite_eq_left partner]
  generalize j_is : (s i).link.toNat = j at *
  split
  · -- the partner is used up
    refine mutual_drop s _ (fun n => n = i ∨ ((s i).link ≠ NONE ∧ n = j)) closed ?_ ?_ mutual_
    · intro n _ which
      try dsimp only
      split
      · exact .inr rfl
      split
      · exact .inr rfl
      · next one two => exact absurd which (not_or.mpr ⟨one, fun h => two h.2⟩)
    · intro n _ out
      obtain ⟨one, two⟩ := not_or.mp out
      try dsimp only
      rw [ite_eq_right one, ite_eq_right (fun is => two ⟨linked, is⟩), ite_eq_right one]
      exact ⟨rfl, rfl, rfl⟩
  by_cases used : (s i).remaining - q = 0
  · refine mutual_drop s _ (fun n => n = i ∨ ((s i).link ≠ NONE ∧ n = j)) closed ?_ ?_ mutual_
    · intro n _ which
      try dsimp only
      by_cases at_j : n = j
      · rw [ite_eq_left at_j]
        exact .inr (ite_eq_left used)
      rcases which with is | ⟨-, is⟩
      · rw [ite_eq_right at_j, ite_eq_left is]
        exact .inr (ite_eq_left used)
      · exact absurd is at_j
    · intro n _ out
      obtain ⟨one, two⟩ := not_or.mp out
      try dsimp only
      rw [ite_eq_right (fun is => two ⟨linked, is⟩), ite_eq_right one]
      exact ⟨rfl, rfl, rfl⟩
  · refine mutual_same s _ (fun n _ => ?_) mutual_
    try dsimp only
    split
    · next is =>
      subst is
      exact ⟨rfl, rfl, rfl⟩
    split
    · next is =>
      subst is
      refine ⟨?_, ?_, rfl⟩ <;> simp
    · exact ⟨rfl, rfl, rfl⟩

theorem answer_mutual {now : UInt64} {s s' : Orders} {a : MatcherRow} {q : LimitBook.Quote}
    (one : Answer now s a q s') (mutual_ : Mutual s) : Mutual s' := by
  obtain ⟨-, -, -, i, small, eligible, -, -, -, rfl⟩ := one
  refine filled_mutual now _ i small _ ?_ (mutual_same s _ (fun n _ => ?_) mutual_)
  · rw [shrunk_self]
    exact eligible.1
  · rcases shrunk_cases s i q.qty a.makerContracts n with is | is <;> rw [is] <;> exact ⟨rfl, rfl, rfl⟩

theorem answers_mutual (now : UInt64) : ∀ (rows : List MatcherRow) (answers : List LimitBook.Quote) (s s' : Orders),
    Answers now s rows answers s' → Mutual s → Mutual s'
  | [], [], _, _, same, m => same ▸ m
  | _ :: os, _ :: as, _, s', ⟨mid, one, more⟩, m =>
    answers_mutual now os as mid s' more (answer_mutual one m)
  | [], _ :: _, _, _, no, _ => no.elim
  | _ :: _, [], _, _, no, _ => no.elim

/-- Placing into a book with mutual links keeps them mutual. -/
theorem placed_mutual (s : Orders) (r : Request) (small : r.slot.toNat < 8) (good : GoodLink s r)
    (mutual_ : Mutual s) :
    Mutual (if r.link = NONE then Audit.set (removed s r.slot.toNat) r.slot.toNat (Place.order r)
      else Audit.set (Audit.set (removed s r.slot.toNat) r.slot.toNat (Place.order r)) r.link.toNat
        { (Audit.set (removed s r.slot.toNat) r.slot.toNat (Place.order r)) r.link.toNat with link := r.slot }) := by
  have none : NONE.toNat = 255 := by decide
  have after := removed_mutual s _ small mutual_
  have empty_i : ((removed s r.slot.toNat) r.slot.toNat).active = 0 := by
    unfold removed Audit.set
    dsimp only
    rw [ite_eq_left rfl]
    rfl
  generalize slot : r.slot.toNat = i at *
  generalize R : removed s i = t at *
  -- no live order links to the empty slot
  have free : ∀ n < 8, (t n).active ≠ 0 → (t n).link ≠ NONE → (t n).link.toNat ≠ i := fun n hn a l is => by
    obtain ⟨-, -, alive, -, -⟩ := after n hn a l
    exact alive (is ▸ empty_i)
  by_cases unlinked : r.link = NONE
  · rw [ite_eq_left unlinked]
    intro n hn active linked
    by_cases here : n = i
    · subst here
      unfold Audit.set at linked
      rw [ite_eq_left rfl] at linked
      exact absurd unlinked linked
    have kept : (Audit.set t i (Place.order r)) n = t n := ite_eq_right here
    rw [kept] at active linked ⊢
    obtain ⟨lt, apart, alive, back, market⟩ := after n hn active linked
    have other : (Audit.set t i (Place.order r)) (t n).link.toNat = t (t n).link.toNat :=
      ite_eq_right (free n hn active linked)
    rw [other]
    exact ⟨lt, apart, alive, back, market⟩
  rw [ite_eq_right unlinked]
  obtain ⟨lt, apart, live, market, mine⟩ := good unlinked
  rw [slot] at apart mine
  generalize j_is : r.link.toNat = j at *
  -- the partner has no link any more
  have partner : (t j).active ≠ 0 ∧ (t j).link = NONE ∧ (t j).market = r.market := by
    subst R
    unfold removed Audit.set
    dsimp only
    rw [ite_eq_right apart]
    cases found : linkedBack s i with
    | some k =>
      dsimp only
      split
      · next is => subst is; exact ⟨live, rfl, market⟩
      · next not =>
        refine ⟨live, ?_, market⟩
        rcases mine with h | h
        · exact h
        · refine absurd ?_ not
          have isLinked : (s j).link ≠ NONE := fun e => by rw [e, none] at h; omega
          obtain ⟨-, -, alive, back, -⟩ := mutual_ j lt live isLinked
          rw [h] at alive back
          unfold linkedBack at found
          dsimp only at found
          rw [ite_eq_left ⟨alive, back.symm ▸ lt, back.symm ▸ apart, back.symm ▸ live, back.symm ▸ h⟩, back] at found
          exact Option.some.inj found
    | none =>
      dsimp only
      refine ⟨live, ?_, market⟩
      rcases mine with h | h
      · exact h
      have isLinked : (s j).link ≠ NONE := fun e => by rw [e, none] at h; omega
      obtain ⟨-, -, alive, back, -⟩ := mutual_ j lt live isLinked
      rw [h] at alive back
      unfold linkedBack at found
      dsimp only at found
      rw [ite_eq_left ⟨alive, back.symm ▸ lt, back.symm ▸ apart, back.symm ▸ live, back.symm ▸ h⟩] at found
      cases found
  obtain ⟨alive, free_j, same⟩ := partner
  have at_slot : (Audit.set (Audit.set t i (Place.order r)) j
      { (Audit.set t i (Place.order r)) j with link := r.slot }) i = Place.order r :=
    (ite_eq_right (Ne.symm apart)).trans (ite_eq_left rfl)
  have at_j : (Audit.set (Audit.set t i (Place.order r)) j
      { (Audit.set t i (Place.order r)) j with link := r.slot }) j = { (t j) with link := r.slot } := by
    unfold Audit.set
    simp only [ite_eq_left, ite_eq_right apart]
  have elsewhere : ∀ n, n ≠ i → n ≠ j → (Audit.set (Audit.set t i (Place.order r)) j
      { (Audit.set t i (Place.order r)) j with link := r.slot }) n = t n := fun n a b =>
    (ite_eq_right b).trans (ite_eq_right a)
  generalize (Audit.set (Audit.set t i (Place.order r)) j
    { (Audit.set t i (Place.order r)) j with link := r.slot }) = b at at_slot at_j elsewhere ⊢
  intro n hn active linked
  by_cases here : n = i
  · subst here
    rw [at_slot]
    show r.link.toNat < 8 ∧ r.link.toNat ≠ n ∧ _ ∧ _ ∧ _
    have names : (Place.order r).link.toNat = j := j_is
    rw [names, at_j]
    exact ⟨names.symm ▸ lt, names.symm ▸ apart, alive, slot, same⟩
  by_cases there : n = j
  · subst there
    rw [at_j]
    show r.slot.toNat < 8 ∧ r.slot.toNat ≠ n ∧ _ ∧ _ ∧ _
    rw [slot, at_slot]
    exact ⟨small, Ne.symm apart, by show (1 : UInt8) ≠ 0; decide, j_is, same.symm⟩
  rw [elsewhere n here there] at active linked ⊢
  obtain ⟨lt', apart', alive', back, market'⟩ := after n hn active linked
  have not_j : (t n).link.toNat ≠ j := fun is => by
    rw [is, free_j, none] at back
    omega
  rw [elsewhere _ (free n hn active linked) not_j]
  exact ⟨lt', apart', alive', back, market'⟩

theorem Change.mutual {sg : List Pubkey} {old new : ByteArray} (change : Change sg old new)
    (before : Mutual (view old).order) : Mutual (view new).order := by
  have of : ∀ (s : Orders), (∀ i < 8, (view new).order i = s i) → Mutual s → Mutual (view new).order :=
    fun s is m => mutual_same s _ (fun n hn => by rw [is n hn]; exact ⟨rfl, rfl, rfl⟩) m
  cases change with
  | same is => exact is ▸ before
  | place d allowed effect olds news _ =>
    subst olds news
    obtain ⟨-, -, -, -, small, -, good⟩ := allowed
    exact of _ effect.2.2.2 (placed_mutual _ _ small good before)
  | quoted d effect olds news =>
    subst olds news
    obtain ⟨answers, s', promised, -, -, orders, -⟩ := effect
    exact of _ orders (answers_mutual _ _ _ _ _ promised before)
  | cancel d allowed effect olds news _ =>
    subst olds news
    exact of _ effect.2.2.2 (removed_mutual _ _ (allowed : Audit.Cancel.Allowed d).2.2.2.2 before)
  | cancelAll d _ effect olds news _ =>
    subst olds news
    exact of _ effect.2.2.2 (fun _ _ active => absurd rfl active)
  | crank d _ effect olds news =>
    subst olds news
    refine of _ effect.2.2.2 (mutual_same _ _ (fun n _ => ?_) before)
    unfold Audit.set
    split
    · next is => subst is; exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩

theorem links_call (c c' : Chain) (sg : List Pubkey) (pid : Pubkey) (system : pid ≠ systemProgId)
    (kept : Kept (fun data => Mutual (view data).order) pid c) (call : Call c c' sg pid) :
    Kept (fun data => Mutual (view data).order) pid c' := by
  rcases call with ⟨d, ok, cd, done, -, pd⟩ | ⟨d, ok, cd, done, -, pd⟩ |
    ⟨d, ok, cd, done, -, pd⟩ | ⟨d, ok, cd, done, -, pd⟩ | ⟨d, ok, cd, done, -, pd⟩ | ⟨d, ok, cd, done, -, pd⟩
  all_goals
    rw [← done, ← pd]
    rw [← cd, ← pd] at kept
    rw [← pd] at system
  · obtain ⟨-, effect, only, others⟩ := init_both d ok
    refine kept_attempt d ok system kept 0 only others (fun _ n small active => absurd ?_ active)
    rw [effect.2.2.1 n small]
    rfl
  · obtain ⟨allowed, effect, only, others⟩ := place_both d ok
    exact kept_attempt d ok system kept 0 only others
      (Change.mutual (.place d allowed effect rfl rfl rfl))
  · obtain ⟨-, effect, only, others⟩ := quote_both d ok
    exact kept_attempt d ok system kept 0 only others (Change.mutual (sg := []) (.quoted d effect rfl rfl))
  · obtain ⟨allowed, effect, only, others⟩ := cancel_both d ok
    exact kept_attempt d ok system kept 0 only others
      (Change.mutual (.cancel d allowed effect rfl rfl rfl))
  · obtain ⟨allowed, effect, only, others⟩ := cancelAll_both d ok
    exact kept_attempt d ok system kept 0 only others
      (Change.mutual (.cancelAll d allowed effect rfl rfl rfl))
  · obtain ⟨allowed, effect, only, others⟩ := crank_both d ok
    exact kept_attempt d ok system kept 0 only others (Change.mutual (sg := []) (.crank d allowed effect rfl rfl))

theorem linksAreMutual : Audit.LinksAreMutual := by
  intro dep c reached k book
  obtain ⟨live, owned, -, -⟩ := book
  have zeros : ∀ data : ByteArray, (∀ i, byteArrayRead data i = 0) → Mutual (view data).order :=
    fun data none n _ active => absurd (show ((view data).order n).active = 0 from none _) active
  cases get : c.accts k with
  | none => exact absurd (by simp [Chain.acctOrEmpty, get]) live
  | some a =>
    have is : c.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, get]
    rw [is] at owned ⊢
    exact kept_reached zeros links_call dep c reached _ a get owned

end Percolator.LimitBook.Proofs
