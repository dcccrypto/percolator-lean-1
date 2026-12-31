import Percolator.Incentives.Proofs.EpochInv

/-!
# Percolator.Incentives.Proofs.EpochStep

The invariant is kept by every kind of change that an instruction can make to the configs, targets and pools.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify

/-- The account is no config, target or pool. -/
def Nothing (pid : Pubkey) (c : Chain) (k : Pubkey) : Prop :=
  (c.acctOrEmpty k).owner = pid → (c.acctOrEmpty k).data.size ∈ [208, 104, 168] →
    byteArrayReadU32 (c.acctOrEmpty k).data 0 = 0

/-- Nothing that the invariant looks at changes at `k`. -/
def Quiet (pid : Pubkey) (c c' : Chain) (k : Pubkey) : Prop :=
  ((c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧ (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data ∧
      ((c.acctOrEmpty k).lamports ≠ 0 → (c'.acctOrEmpty k).lamports ≠ 0)) ∨
    (Nothing pid c k ∧ Nothing pid c' k)

/-- The three records that the invariant looks at. -/
def Counted (size : UInt64) (tag : UInt32) : Prop :=
  size.toNat ∈ [208, 104, 168] ∧ tag ≠ 0

theorem counted_config : Counted IncentiveConfig.size CONFIG := by unfold Counted; decide
theorem counted_building : Counted IncentiveConfig.size BUILDING := by unfold Counted; decide
theorem counted_target : Counted IncentiveTarget.size TARGET := by unfold Counted; decide
theorem counted_pool : Counted EpochPool.size POOL := by unfold Counted; decide

theorem Nothing.not_rec {pid : Pubkey} {c : Chain} {k : Pubkey} {size : UInt64} {tag : UInt32}
    (none : Nothing pid c k) (counted : Counted size tag) : ¬Rec pid c k size tag := fun r =>
  counted.2 (r.2.2.symm.trans (none r.1 (r.2.1 ▸ counted.1)))

theorem Quiet.back {pid : Pubkey} {c c' : Chain} {k : Pubkey} {size : UInt64} {tag : UInt32}
    (quiet : Quiet pid c c' k) (counted : Counted size tag) (r : Rec pid c' k size tag) :
    Rec pid c k size tag ∧ (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data := by
  rcases quiet with ⟨owner, data, -⟩ | ⟨-, none⟩
  · unfold Rec at r ⊢
    rw [owner, data] at r
    exact ⟨r, data⟩
  · exact absurd r (none.not_rec counted)

theorem Quiet.keep {pid : Pubkey} {c c' : Chain} {k : Pubkey} {size : UInt64} {tag : UInt32}
    (quiet : Quiet pid c c' k) (counted : Counted size tag) (r : Rec pid c k size tag) :
    Rec pid c' k size tag ∧ (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data ∧
      ((c.acctOrEmpty k).lamports ≠ 0 → (c'.acctOrEmpty k).lamports ≠ 0) := by
  rcases quiet with ⟨owner, data, lamports⟩ | ⟨none, -⟩
  · unfold Rec at r ⊢
    rw [owner, data]
    exact ⟨r, rfl, lamports⟩
  · exact absurd r (none.not_rec counted)

/-- A record of one size is none of another. -/
theorem Rec.size_of {pid : Pubkey} {c : Chain} {k : Pubkey} {s₁ s₂ : UInt64} {t₁ t₂ : UInt32}
    (a : Rec pid c k s₁ t₁) (b : Rec pid c k s₂ t₂) : s₁.toNat = s₂.toNat := a.2.1.symm.trans b.2.1

theorem cfg_not_pool {pid : Pubkey} {c : Chain} {k : Pubkey} (a : IsCfg pid c k) : ¬IsPool pid c k := fun b => by
  rcases a with a | a <;> exact absurd (a.size_of b) (by decide)
theorem cfg_not_target {pid : Pubkey} {c : Chain} {k : Pubkey} (a : IsCfg pid c k) : ¬IsTarget pid c k :=
  fun b => by
    rcases a with a | a <;> exact absurd (a.size_of b) (by decide)
theorem target_not_pool {pid : Pubkey} {c : Chain} {k : Pubkey} (a : IsTarget pid c k) : ¬IsPool pid c k :=
  fun b => absurd (a.size_of b) (by decide)

theorem epochAt_mono (cfg : IncentiveConfig) {a b : UInt64} (le : a.toNat ≤ b.toNat) :
    epochAt cfg a ≤ epochAt cfg b := by
  unfold epochAt
  exact Nat.div_le_div_right (Nat.sub_le_sub_right le _)

theorem sameData {c c' : Chain} {k : Pubkey} (data : (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data) :
    configAt c' k = configAt c k ∧ targetAt c' k = targetAt c k ∧ poolAt c' k = poolAt c k := by
  unfold configAt targetAt poolAt
  rw [data]
  exact ⟨rfl, rfl, rfl⟩

/-! ### The reserve is what the targets hold -/

theorem rsv_mono {pid : Pubkey} {c c' : Chain} {g k : Pubkey}
    (keep : IsTarget pid c k → IsTarget pid c' k ∧ targetAt c' k = targetAt c k) : rsv pid c g k ≤ rsv pid c' g k := by
  unfold rsv
  by_cases is : IsTarget pid c k ∧ (targetAt c k).cfg = g
  · obtain ⟨now, same⟩ := keep is.1
    rw [ite_eq_left is, ite_eq_left (c := IsTarget pid c' k ∧ (targetAt c' k).cfg = g) ⟨now, same ▸ is.2⟩, same]
    exact Nat.le_refl _
  · rw [ite_eq_right is]
    exact Nat.zero_le _

/-- A target of `c'` that was one of `c` with the same record counts no more than it did. -/
theorem cnt_back {pid : Pubkey} {c c' : Chain} {g k : Pubkey}
    (back : IsTarget pid c' k → IsTarget pid c k ∧ targetAt c' k = targetAt c k) : cnt pid c' g k ≤ cnt pid c g k := by
  unfold cnt
  by_cases is : IsTarget pid c' k ∧ (targetAt c' k).cfg = g
  · obtain ⟨was, same⟩ := back is.1
    rw [ite_eq_left is, ite_eq_left (c := IsTarget pid c k ∧ (targetAt c k).cfg = g) ⟨was, same ▸ is.2⟩]
    exact Nat.le_refl _
  · rw [ite_eq_right is]
    exact Nat.zero_le _

theorem sum_cnt_back {pid : Pubkey} {c c' : Chain} {g : Pubkey}
    (back : ∀ k, IsTarget pid c' k → IsTarget pid c k ∧ targetAt c' k = targetAt c k) {n : Nat}
    (sum : ∀ L : List Pubkey, L.Nodup → (L.map (cnt pid c g)).sum ≤ n) (L : List Pubkey) (nodup : L.Nodup) :
    (L.map (cnt pid c' g)).sum ≤ n :=
  Nat.le_trans (sum_le_sum L fun k _ => cnt_back (back k)) (sum L nodup)

theorem cov_mono {pid : Pubkey} {c c' : Chain} {g : Pubkey} (width : wr c' g = wr c g)
    (le : ∀ k, rsv pid c g k ≤ rsv pid c' g k)
    (cov : ∃ L : List Pubkey, L.Nodup ∧ wr c g ≤ (L.map (rsv pid c g)).sum) :
    ∃ L : List Pubkey, L.Nodup ∧ wr c' g ≤ (L.map (rsv pid c' g)).sum := by
  obtain ⟨L, nodup, whole⟩ := cov
  exact ⟨L, nodup, width ▸ Nat.le_trans whole (sum_le_sum L fun k _ => le k)⟩

/-- A list with `t` in front of it covers what it covered, but for what `t` changed. -/
theorem sum_front {f f' : Pubkey → Nat} {t : Pubkey} (le : ∀ k, k ≠ t → f k ≤ f' k) (L : List Pubkey)
    (nodup : L.Nodup) : (L.map f).sum + f' t ≤ ((t :: L.filter (· != t)).map f').sum + f t := by
  have out : ∀ M : List Pubkey, t ∉ M → (M.map f).sum ≤ ((M.filter (· != t)).map f').sum := by
    intro M
    induction M with
    | nil => exact fun _ => Nat.le_refl _
    | cons a M ih =>
      intro no
      have ne : t ≠ a := fun h => no (h ▸ List.mem_cons_self)
      have rest : t ∉ M := fun h => no (List.mem_cons_of_mem _ h)
      rw [List.filter_cons_of_pos (p := (· != t)) (bne_iff_ne.mpr (Ne.symm ne))]
      exact Nat.add_le_add (le a (Ne.symm ne)) (ih rest)
  have most : (L.map f).sum ≤ ((L.filter (· != t)).map f').sum + f t := by
    induction L with
    | nil => exact Nat.zero_le _
    | cons a L ih =>
      obtain ⟨first, rest⟩ := List.nodup_cons.mp nodup
      by_cases here : a = t
      · subst here
        rw [List.filter_cons_of_neg (p := (· != a)) (by simp)]
        have := out L first
        show f a + (L.map f).sum ≤ _
        omega
      · rw [List.filter_cons_of_pos (p := (· != t)) (bne_iff_ne.mpr here)]
        have := ih rest
        have := le a here
        show f a + (L.map f).sum ≤ f' a + ((L.filter (· != t)).map f').sum + f t
        omega
  show _ ≤ f' t + ((L.filter (· != t)).map f').sum + f t
  omega

/-- The records of `c'` are records of `c`, unchanged, and the configs and targets of `c` are all still there. -/
theorem keeps_sub {pid : Pubkey} {c c' : Chain}
    (back : ∀ k size tag, Counted size tag → Rec pid c' k size tag →
      Rec pid c k size tag ∧ (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data)
    (keep : ∀ k, IsCfg pid c k ∨ IsTarget pid c k → (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data ∧ (c'.acctOrEmpty k).lamports ≠ 0)
    (later : c.slot.toNat ≤ c'.slot.toNat) (inv : EpochInv pid c) : EpochInv pid c' := by
  have still (k : Pubkey) (size : UInt64) (tag : UInt32) (is : IsCfg pid c k ∨ IsTarget pid c k)
      (r : Rec pid c k size tag) : Rec pid c' k size tag := by
    obtain ⟨owner, data, -⟩ := keep k is
    unfold Rec at r ⊢
    rw [owner, data]
    exact r
  have cfgKeep (k : Pubkey) (a : Active pid c k) : Active pid c' k ∧ configAt c' k = configAt c k :=
    ⟨still k _ _ (.inl (.inl a)) a, (sameData (keep k (.inl (.inl a))).2.1).1⟩
  have cfgBack (k : Pubkey) (a : IsCfg pid c' k) : IsCfg pid c k ∧ configAt c' k = configAt c k := by
    rcases a with a | a
    · have b := back k _ _ counted_config a
      exact ⟨.inl b.1, (sameData b.2).1⟩
    · have b := back k _ _ counted_building a
      exact ⟨.inr b.1, (sameData b.2).1⟩
  have cfgOn (k : Pubkey) (a : IsCfg pid c k) : IsCfg pid c' k := by
    rcases a with a | a
    · exact .inl (still k _ _ (.inl (.inl a)) a)
    · exact .inr (still k _ _ (.inl (.inr a)) a)
  have poolBack (k : Pubkey) (a : IsPool pid c' k) : IsPool pid c k ∧ poolAt c' k = poolAt c k :=
    have b := back k _ _ counted_pool a
    ⟨b.1, (sameData b.2).2.2⟩
  constructor
  · rintro k (a | a)
    · exact (keep k (.inl (cfgBack k a).1)).2.2
    · exact (keep k (.inr (back k _ _ counted_target a).1)).2.2
  · intro k a
    obtain ⟨was, same⟩ := poolBack k a
    obtain ⟨config, past, paid, backed, born⟩ := inv.pool k was
    obtain ⟨config', cfgSame⟩ := cfgKeep _ config
    have mono : epochNow c (poolAt c k).cfg ≤ epochNow c' (poolAt c k).cfg := by
      unfold epochNow
      rw [cfgSame]
      exact epochAt_mono _ later
    refine ⟨same ▸ config', same ▸ Nat.le_trans past mono, same ▸ paid, ?_,
      by rw [same, cfgSame]
         exact Nat.le_trans born later⟩
    rw [same]
    intro now cap
    obtain ⟨is, tcfg, bound⟩ := backed (Nat.le_antisymm past (now ▸ mono)) cap
    have target := (sameData (keep _ (.inr is)).2.1).2.1
    refine ⟨still _ _ _ (.inr is) is, by rw [target]; exact tcfg, ?_⟩
    unfold weightAt
    rw [cfgSame, target]
    exact bound
  · intro k a
    have b := back k _ _ counted_target a
    rw [(sameData b.2).2.1]
    exact cfgOn _ (inv.target k b.1)
  · intro g a
    obtain ⟨was, same⟩ := cfgBack g a
    have width : wr c' g = wr c g := by unfold wr; rw [same]
    obtain ⟨sum, most⟩ := inv.reserve g was
    refine ⟨fun L nodup => ?_, width ▸ most⟩
    rw [width]
    refine Nat.le_trans (sum_le_sum L fun k _ => ?_) (sum L nodup)
    unfold rsv
    by_cases is : IsTarget pid c' k ∧ (targetAt c' k).cfg = g
    · have b := back k _ _ counted_target is.1
      have target := (sameData b.2).2.1
      rw [ite_eq_left is, ite_eq_left (c := IsTarget pid c k ∧ (targetAt c k).cfg = g) ⟨b.1, target ▸ is.2⟩, target]
      exact Nat.le_refl _
    · rw [ite_eq_right is]
      exact Nat.zero_le _
  · intro g e L nodup here
    have old : ∀ k ∈ L, IsPool pid c k ∧ (poolAt c k).cfg = g ∧ (poolAt c k).epoch = e := fun k listed => by
      obtain ⟨is, cfg, epoch⟩ := here k listed
      obtain ⟨was, same⟩ := poolBack k is
      exact ⟨was, same ▸ cfg, same ▸ epoch⟩
    have caps : (L.map fun k => (poolAt c' k).epochMintCap.toNat) = L.map fun k => (poolAt c k).epochMintCap.toNat :=
      List.map_congr_left fun k listed => by rw [(poolBack k (here k listed).1).2]
    rw [caps]
    cases L with
    | nil => exact Nat.zero_le _
    | cons first rest =>
      obtain ⟨was, mine, -⟩ := old first List.mem_cons_self
      have active := (cfgKeep _ (inv.pool first was).config).2
      rw [mine] at active
      rw [active]
      exact inv.within g e _ nodup old
  · intro g a
    obtain ⟨was, same⟩ := cfgBack g a
    rw [same]
    exact inv.bounds g was
  · intro g a
    obtain ⟨was, same⟩ := cfgBack g a
    rw [same]
    exact sum_cnt_back (fun k is => have b := back k _ _ counted_target is
      ⟨b.1, (sameData b.2).2.1⟩) (inv.counted g was)
  · intro g a
    obtain ⟨was, same⟩ := cfgBack g a
    refine cov_mono (by unfold wr; rw [same]) (fun k => rsv_mono fun is => ?_) (inv.covered g was)
    exact ⟨still _ _ _ (.inr is) is, (sameData (keep k (.inr is)).2.1).2.1⟩

theorem keeps_quiet {pid : Pubkey} {c c' : Chain} (quiet : ∀ k, Quiet pid c c' k) (slot : c'.slot = c.slot)
    (inv : EpochInv pid c) : EpochInv pid c' := by
  refine keeps_sub (fun k _ _ counted r => (quiet k).back counted r) (fun k is => ?_) (slot ▸ Nat.le_refl _) inv
  have lamports := inv.alive k is
  have kept : ∀ size tag, Counted size tag → Rec pid c k size tag →
      (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧ (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data ∧
      (c'.acctOrEmpty k).lamports ≠ 0 := fun size tag counted r => by
    obtain ⟨r', data, live⟩ := (quiet k).keep counted r
    exact ⟨r'.1.trans r.1.symm, data, live lamports⟩
  rcases is with (a | a) | a
  · exact kept _ _ counted_config a
  · exact kept _ _ counted_building a
  · exact kept _ _ counted_target a

/-! ### An instruction that writes a config, and perhaps a target of it -/

/-- What an instruction that writes the config `g` and the target `t` shows. -/
structure CfgChange (pid : Pubkey) (c c' : Chain) (g t : Pubkey) : Prop where
  slot : c'.slot = c.slot
  others : ∀ k, k ≠ g → k ≠ t → Quiet pid c c' k
  was : IsCfg pid c g
  is : IsCfg pid c' g
  lamports : (c'.acctOrEmpty g).lamports ≠ 0
  active : Active pid c g → Active pid c' g ∧ SameSchedule (configAt c g) (configAt c' g) ∧
    rateIn (configAt c' g) (epochNow c g) = rateIn (configAt c g) (epochNow c g)
  /-- `t` is no config or pool, before or after. -/
  apart : ¬IsCfg pid c t ∧ ¬IsPool pid c t ∧ ¬IsCfg pid c' t ∧ ¬IsPool pid c' t
  /-- A target of `g` after: the same weight this epoch if it was there. Or it is gone, with no weight this epoch. -/
  target : Quiet pid c c' t ∨
    (IsTarget pid c' t ∧ (c'.acctOrEmpty t).lamports ≠ 0 ∧ (targetAt c' t).cfg = g ∧
      (IsTarget pid c t → (targetAt c t).cfg = g ∧ weightAt c' t (epochNow c g) = weightAt c t (epochNow c g))) ∨
    (¬IsTarget pid c' t ∧ IsTarget pid c t ∧ (targetAt c t).cfg = g ∧ weightAt c t (epochNow c g) = 0)
  book : wr c' g + rsv pid c g t = wr c g + rsv pid c' g t ∧ wr c' g ≤ FULL
  tally : (configAt c' g).targetCount.toNat + cnt pid c g t = (configAt c g).targetCount.toNat + cnt pid c' g t
  bounds : Bounded (configAt c g) → Bounded (configAt c' g)

theorem keeps_cfg {pid : Pubkey} {c c' : Chain} {g t : Pubkey} (change : CfgChange pid c c' g t)
    (inv : EpochInv pid c) : EpochInv pid c' := by
  obtain ⟨slot, others, was, is, lamports, active, ⟨tCfg, tPool, tCfg', tPool'⟩, target, ⟨book, most⟩, tally,
    bounded⟩ := change
  have gt : g ≠ t := fun same => tCfg (same ▸ was)
  have gPool : ¬IsPool pid c g := cfg_not_pool was
  have gPool' : ¬IsPool pid c' g := cfg_not_pool is
  have gTarget : ¬IsTarget pid c g := cfg_not_target was
  have gTarget' : ¬IsTarget pid c' g := cfg_not_target is
  have poolBack (k : Pubkey) (a : IsPool pid c' k) : IsPool pid c k ∧ poolAt c' k = poolAt c k := by
    have kg : k ≠ g := fun same => gPool' (same ▸ a)
    have kt : k ≠ t := fun same => tPool' (same ▸ a)
    have b := (others k kg kt).back counted_pool a
    exact ⟨b.1, (sameData b.2).2.2⟩
  have cfgKeep (x : Pubkey) (a : Active pid c x) : Active pid c' x ∧ SameSchedule (configAt c x) (configAt c' x) ∧
      rateIn (configAt c' x) (epochNow c x) = rateIn (configAt c x) (epochNow c x) := by
    by_cases xg : x = g
    · subst xg
      exact active a
    have xt : x ≠ t := fun same => tCfg (same ▸ .inl a)
    have kept := (others x xg xt).keep counted_config a
    exact ⟨kept.1, (sameData kept.2.1).1 ▸ SameSchedule.refl _, by rw [(sameData kept.2.1).1]⟩
  have now (x : Pubkey) (a : Active pid c x) : epochNow c' x = epochNow c x := by
    unfold epochNow
    rw [slot]
    exact (cfgKeep x a).2.1.epochAt _
  have cfgOn (x : Pubkey) (a : IsCfg pid c x) : IsCfg pid c' x := by
    by_cases xg : x = g
    · exact xg ▸ is
    have xt : x ≠ t := fun same => tCfg (same ▸ a)
    rcases a with a | a
    · exact .inl ((others x xg xt).keep counted_config a).1
    · exact .inr ((others x xg xt).keep counted_building a).1
  -- A target that `c` has and that had a weight this epoch is still there with it.
  have live (k : Pubkey) (x : Pubkey) (a : IsTarget pid c k) (mine : (targetAt c k).cfg = x) (act : Active pid c x)
      (weight : weightAt c k (epochNow c x) ≠ 0) : IsTarget pid c' k ∧ (targetAt c' k).cfg = x ∧
        weightAt c' k (epochNow c x) = weightAt c k (epochNow c x) := by
    have kg : k ≠ g := fun same => gTarget (same ▸ a)
    have quiet (q : Quiet pid c c' k) : IsTarget pid c' k ∧ (targetAt c' k).cfg = x ∧
        weightAt c' k (epochNow c x) = weightAt c k (epochNow c x) := by
      have kept := q.keep counted_target a
      have same := (sameData kept.2.1).2.1
      refine ⟨kept.1, same ▸ mine, ?_⟩
      unfold weightAt
      rw [same]
    by_cases kt : k = t
    · subst kt
      rcases target with q | ⟨there, -, cfg, keeps⟩ | ⟨-, -, cfg, none⟩
      · exact quiet q
      · obtain ⟨old, weights⟩ := keeps a
        have xg : x = g := mine.symm.trans old
        subst xg
        exact ⟨there, cfg, weights⟩
      · have xg : x = g := mine.symm.trans cfg
        subst xg
        exact absurd none weight
    exact quiet (others k kg kt)
  have alive : ∀ k, IsCfg pid c' k ∨ IsTarget pid c' k → (c'.acctOrEmpty k).lamports ≠ 0 := by
    intro k a
    by_cases kg : k = g
    · exact kg ▸ lamports
    have quiet (q : Quiet pid c c' k) : (c'.acctOrEmpty k).lamports ≠ 0 := by
      have kept : ∀ size tag, Counted size tag → Rec pid c' k size tag → (IsCfg pid c k ∨ IsTarget pid c k →
          (c'.acctOrEmpty k).lamports ≠ 0) → (Rec pid c k size tag → IsCfg pid c k ∨ IsTarget pid c k) →
          (c'.acctOrEmpty k).lamports ≠ 0 := fun size tag counted r live is_ =>
        live (is_ (q.back counted r).1)
      have old : ∀ size tag, Counted size tag → Rec pid c k size tag → IsCfg pid c k ∨ IsTarget pid c k →
          (c'.acctOrEmpty k).lamports ≠ 0 := fun size tag counted r a =>
        (q.keep counted r).2.2 (inv.alive k a)
      rcases a with (a | a) | a
      · exact kept _ _ counted_config a (fun x => old _ _ counted_config (q.back counted_config a).1 x)
          (fun r => .inl (.inl r))
      · exact kept _ _ counted_building a (fun x => old _ _ counted_building (q.back counted_building a).1 x)
          (fun r => .inl (.inr r))
      · exact kept _ _ counted_target a (fun x => old _ _ counted_target (q.back counted_target a).1 x)
          (fun r => .inr r)
    by_cases kt : k = t
    · subst kt
      rcases target with q | ⟨-, live_, -⟩ | ⟨gone, -⟩
      · exact quiet q
      · exact live_
      · rcases a with a | a
        · exact absurd a tCfg'
        · exact absurd a gone
    exact quiet (others k kg kt)
  have pools : ∀ k, IsPool pid c' k → PoolFine pid c' k := by
    intro k a
    obtain ⟨old, same⟩ := poolBack k a
    obtain ⟨config, past, paid, backed, born⟩ := inv.pool k old
    obtain ⟨config', schedule, rated⟩ := cfgKeep _ config
    have when_ := now _ config
    refine ⟨same ▸ config', same ▸ when_ ▸ past, same ▸ paid, ?_, ?born⟩
    case born =>
      rw [same, schedule.2.2.2.2, slot]
      exact born
    rw [same]
    intro current cap
    obtain ⟨there, tcfg, bound⟩ := backed (current.trans when_) cap
    have epoch : (poolAt c k).epoch.toNat = epochNow c (poolAt c k).cfg := current.trans when_
    have weight : weightAt c (poolAt c k).target (epochNow c (poolAt c k).cfg) ≠ 0 := fun zero => by
      have most := bound.1
      rw [epoch, zero, Nat.mul_zero, Nat.zero_div] at most
      omega
    obtain ⟨there', tcfg', weights⟩ := live _ _ there tcfg config weight
    refine ⟨there', tcfg', ?_⟩
    unfold budget
    rw [schedule.scheduled, epoch, weights, rated, ← epoch]
    exact bound
  have targets : ∀ k, IsTarget pid c' k → IsCfg pid c' (targetAt c' k).cfg := by
    intro k a
    have kg : k ≠ g := fun same => gTarget' (same ▸ a)
    have quiet (q : Quiet pid c c' k) : IsCfg pid c' (targetAt c' k).cfg := by
      have b := q.back counted_target a
      rw [(sameData b.2).2.1]
      exact cfgOn _ (inv.target k b.1)
    by_cases kt : k = t
    · subst kt
      rcases target with q | ⟨-, -, cfg, -⟩ | ⟨gone, -⟩
      · exact quiet q
      · exact cfg ▸ is
      · exact absurd a gone
    exact quiet (others k kg kt)
  have reserve : ∀ x, IsCfg pid c' x →
      (∀ L : List Pubkey, L.Nodup → (L.map (rsv pid c' x)).sum ≤ wr c' x) ∧ wr c' x ≤ FULL := by
    intro x a
    have rsvSame (y k : Pubkey) (q : Quiet pid c c' k) : rsv pid c' y k = rsv pid c y k := by
      unfold rsv
      by_cases there : IsTarget pid c k
      · have kept := q.keep counted_target there
        have same := (sameData kept.2.1).2.1
        rw [same]
        have still : IsTarget pid c' k := kept.1
        simp only [still, there, true_and]
      · have none : ¬IsTarget pid c' k := fun h => there (q.back counted_target h).1
        simp only [there, none, false_and, ↓reduceIte]
    have zero (y : Pubkey) (d : Chain) (k : Pubkey) (none : ¬IsTarget pid d k) : rsv pid d y k = 0 := by
      unfold rsv
      rw [ite_eq_right fun h => none h.1]
    by_cases xg : x = g
    · subst xg
      refine ⟨fun L nodup => ?_, most⟩
      refine sum_update (f := rsv pid c x) (x := t) (fun k kt => ?_) (inv.reserve x was).1 book L nodup
      by_cases kg : k = x
      · rw [kg, zero x c' x gTarget', zero x c x gTarget]
      · exact rsvSame x k (others k kg kt)
    have xt : x ≠ t := fun same => tCfg' (same ▸ a)
    have q := others x xg xt
    have old : IsCfg pid c x ∧ configAt c' x = configAt c x := by
      rcases a with a | a
      · have b := q.back counted_config a
        exact ⟨.inl b.1, (sameData b.2).1⟩
      · have b := q.back counted_building a
        exact ⟨.inr b.1, (sameData b.2).1⟩
    have width : wr c' x = wr c x := by unfold wr; rw [old.2]
    obtain ⟨sum, atMost⟩ := inv.reserve x old.1
    refine ⟨fun L nodup => ?_, width ▸ atMost⟩
    rw [width]
    refine Nat.le_trans (sum_le_sum L fun k _ => ?_) (sum L nodup)
    by_cases kg : k = g
    · rw [kg, zero x c' g gTarget']
      exact Nat.zero_le _
    by_cases kt : k = t
    · subst kt
      rcases target with q | ⟨-, -, cfg, -⟩ | ⟨gone, -⟩
      · exact Nat.le_of_eq (rsvSame x k q)
      · have : rsv pid c' x k = 0 := by
          unfold rsv
          rw [ite_eq_right fun h => xg (h.2.symm.trans cfg)]
        omega
      · rw [zero x c' k gone]
        exact Nat.zero_le _
    exact Nat.le_of_eq (rsvSame x k (others k kg kt))
  have counted : ∀ x, IsCfg pid c' x → ∀ L : List Pubkey, L.Nodup →
      (L.map (cnt pid c' x)).sum ≤ (configAt c' x).targetCount.toNat := by
    intro x a
    have cntSame (y k : Pubkey) (q : Quiet pid c c' k) : cnt pid c' y k = cnt pid c y k := by
      unfold cnt
      by_cases there : IsTarget pid c k
      · have kept := q.keep counted_target there
        have same := (sameData kept.2.1).2.1
        rw [same]
        have still : IsTarget pid c' k := kept.1
        simp only [still, there, true_and]
      · have none : ¬IsTarget pid c' k := fun h => there (q.back counted_target h).1
        simp only [there, none, false_and, ↓reduceIte]
    have zero (y : Pubkey) (d : Chain) (k : Pubkey) (none : ¬IsTarget pid d k) : cnt pid d y k = 0 := by
      unfold cnt
      rw [ite_eq_right fun h => none h.1]
    by_cases xg : x = g
    · subst xg
      refine fun L nodup => ?_
      refine sum_update (f := cnt pid c x) (x := t) (fun k kt => ?_) (inv.counted x was) tally L nodup
      by_cases kg : k = x
      · rw [kg, zero x c' x gTarget', zero x c x gTarget]
      · exact cntSame x k (others k kg kt)
    have xt : x ≠ t := fun same => tCfg' (same ▸ a)
    have q := others x xg xt
    have old : IsCfg pid c x ∧ configAt c' x = configAt c x := by
      rcases a with a | a
      · have b := q.back counted_config a
        exact ⟨.inl b.1, (sameData b.2).1⟩
      · have b := q.back counted_building a
        exact ⟨.inr b.1, (sameData b.2).1⟩
    refine fun L nodup => ?_
    rw [old.2]
    refine Nat.le_trans (sum_le_sum L fun k _ => ?_) (inv.counted x old.1 L nodup)
    by_cases kg : k = g
    · rw [kg, zero x c' g gTarget']
      exact Nat.zero_le _
    by_cases kt : k = t
    · subst kt
      rcases target with q | ⟨-, -, cfg, -⟩ | ⟨gone, -⟩
      · exact Nat.le_of_eq (cntSame x k q)
      · have : cnt pid c' x k = 0 := by
          unfold cnt
          rw [ite_eq_right fun h => xg (h.2.symm.trans cfg)]
        omega
      · rw [zero x c' k gone]
        exact Nat.zero_le _
    exact Nat.le_of_eq (cntSame x k (others k kg kt))
  have bounds : ∀ x, IsCfg pid c' x → Bounded (configAt c' x) := by
    intro x a
    by_cases xg : x = g
    · subst xg
      exact bounded (inv.bounds x was)
    · have xt : x ≠ t := fun same => tCfg' (same ▸ a)
      have old : configAt c' x = configAt c x ∧ IsCfg pid c x := by
        have q := others x xg xt
        rcases a with a | a
        · have b := q.back counted_config a
          exact ⟨(sameData b.2).1, .inl b.1⟩
        · have b := q.back counted_building a
          exact ⟨(sameData b.2).1, .inr b.1⟩
      rw [old.1]
      exact inv.bounds x old.2
  have covered : ∀ x, IsCfg pid c' x → ∃ L : List Pubkey, L.Nodup ∧ wr c' x ≤ (L.map (rsv pid c' x)).sum := by
    intro x a
    have others' (k : Pubkey) (kt : k ≠ t) : rsv pid c x k ≤ rsv pid c' x k := by
      by_cases kg : k = g
      · have none : ¬IsTarget pid c k := kg ▸ gTarget
        unfold rsv
        rw [ite_eq_right fun h => none h.1]
        exact Nat.zero_le _
      exact rsv_mono fun is => ⟨((others k kg kt).keep counted_target is).1,
        (sameData ((others k kg kt).keep counted_target is).2.1).2.1⟩
    by_cases xg : x = g
    · subst xg
      obtain ⟨L, nodup, whole⟩ := inv.covered x was
      refine ⟨t :: L.filter (· != t), List.nodup_cons.mpr ⟨by simp, nodup.filter _⟩, ?_⟩
      have := sum_front others' L nodup
      omega
    have xt : x ≠ t := fun same => tCfg' (same ▸ a)
    have old : configAt c' x = configAt c x ∧ IsCfg pid c x := by
      have q := others x xg xt
      rcases a with a | a
      · have b := q.back counted_config a
        exact ⟨(sameData b.2).1, .inl b.1⟩
      · have b := q.back counted_building a
        exact ⟨(sameData b.2).1, .inr b.1⟩
    refine cov_mono (by unfold wr; rw [old.1]) (fun k => ?_) (inv.covered x old.2)
    by_cases kt : k = t
    · subst kt
      rcases target with q | ⟨-, -, -, was'⟩ | ⟨-, -, cfg, -⟩
      · exact rsv_mono fun is => ⟨(q.keep counted_target is).1, (sameData (q.keep counted_target is).2.1).2.1⟩
      · unfold rsv
        rw [ite_eq_right fun h => xg (h.2.symm.trans (was' h.1).1)]
        exact Nat.zero_le _
      · unfold rsv
        rw [ite_eq_right fun h => xg (h.2.symm.trans cfg)]
        exact Nat.zero_le _
    exact others' k kt
  refine ⟨alive, pools, targets, reserve, fun x e L nodup here => ?_, bounds, counted, covered⟩
  have old : ∀ k ∈ L, IsPool pid c k ∧ (poolAt c k).cfg = x ∧ (poolAt c k).epoch = e := fun k listed => by
    obtain ⟨a, cfg, epoch⟩ := here k listed
    obtain ⟨b, same⟩ := poolBack k a
    exact ⟨b, same ▸ cfg, same ▸ epoch⟩
  have caps : (L.map fun k => (poolAt c' k).epochMintCap.toNat) = L.map fun k => (poolAt c k).epochMintCap.toNat :=
    List.map_congr_left fun k listed => by rw [(poolBack k (here k listed).1).2]
  rw [caps]
  cases L with
  | nil => exact Nat.zero_le _
  | cons first rest =>
    obtain ⟨b, mine, -⟩ := old first List.mem_cons_self
    have act := (inv.pool first b).config
    rw [mine] at act
    rw [(cfgKeep x act).2.1.scheduled]
    exact inv.within x e _ nodup old

/-! ### A new config -/

theorem keeps_new {pid : Pubkey} {c c' : Chain} {g : Pubkey} (slot : c'.slot = c.slot)
    (others : ∀ k, k ≠ g → Quiet pid c c' k) (fresh : Rec pid c g IncentiveConfig.size 0)
    (is : Rec pid c' g IncentiveConfig.size BUILDING) (lamports : (c'.acctOrEmpty g).lamports ≠ 0)
    (empty : wr c' g = 0) (bounded : Bounded (configAt c' g)) (inv : EpochInv pid c) : EpochInv pid c' := by
  have gCfg : ¬IsCfg pid c g := fun a => by
    rcases a with a | a <;> exact absurd (a.2.2.symm.trans fresh.2.2) (by decide)
  have gCfg' : IsCfg pid c' g := .inr is
  have gPool : ¬IsPool pid c' g := cfg_not_pool gCfg'
  have gTarget' : ¬IsTarget pid c' g := cfg_not_target gCfg'
  have ne (k : Pubkey) (a : IsCfg pid c k) : k ≠ g := fun same => gCfg (same ▸ a)
  have poolBack (k : Pubkey) (a : IsPool pid c' k) : IsPool pid c k ∧ poolAt c' k = poolAt c k := by
    have b := (others k fun same => gPool (same ▸ a)).back counted_pool a
    exact ⟨b.1, (sameData b.2).2.2⟩
  have targetBack (k : Pubkey) (a : IsTarget pid c' k) :
      IsTarget pid c k ∧ targetAt c' k = targetAt c k ∧ k ≠ g := by
    have kg : k ≠ g := fun same => gTarget' (same ▸ a)
    have b := (others k kg).back counted_target a
    exact ⟨b.1, (sameData b.2).2.1, kg⟩
  have cfgKeep (x : Pubkey) (a : Active pid c x) : Active pid c' x ∧ configAt c' x = configAt c x := by
    have kept := (others x (ne x (.inl a))).keep counted_config a
    exact ⟨kept.1, (sameData kept.2.1).1⟩
  have cfgOn (x : Pubkey) (a : IsCfg pid c x) : IsCfg pid c' x := by
    rcases a with a | a
    · exact .inl ((others x (ne x (.inl a))).keep counted_config a).1
    · exact .inr ((others x (ne x (.inr a))).keep counted_building a).1
  have bounds : ∀ x, IsCfg pid c' x → Bounded (configAt c' x) := by
    intro x a
    by_cases xg : x = g
    · exact xg ▸ bounded
    · have old : configAt c' x = configAt c x ∧ IsCfg pid c x := by
        have q := others x xg
        rcases a with a | a
        · have b := q.back counted_config a
          exact ⟨(sameData b.2).1, .inl b.1⟩
        · have b := q.back counted_building a
          exact ⟨(sameData b.2).1, .inr b.1⟩
      rw [old.1]
      exact inv.bounds x old.2
  have counted : ∀ x, IsCfg pid c' x → ∀ L : List Pubkey, L.Nodup →
      (L.map (cnt pid c' x)).sum ≤ (configAt c' x).targetCount.toNat := by
    intro x a
    have back (k : Pubkey) (is : IsTarget pid c' k) : IsTarget pid c k ∧ targetAt c' k = targetAt c k :=
      ⟨(targetBack k is).1, (targetBack k is).2.1⟩
    by_cases xg : x = g
    · have none (k : Pubkey) : cnt pid c' x k = 0 := by
        unfold cnt
        refine ite_eq_right fun h => ?_
        have old := back k h.1
        have mine : (targetAt c k).cfg = g := by rw [← old.2, h.2, xg]
        exact gCfg (mine ▸ inv.target k old.1)
      intro L _
      have zero : (L.map (cnt pid c' x)).sum = 0 := by
        clear ‹L.Nodup›
        induction L with
        | nil => rfl
        | cons k L ih => rw [List.map_cons, List.sum_cons, none, ih]
      rw [zero]
      exact Nat.zero_le _
    have old : configAt c' x = configAt c x ∧ IsCfg pid c x := by
      have q := others x xg
      rcases a with a | a
      · have b := q.back counted_config a
        exact ⟨(sameData b.2).1, .inl b.1⟩
      · have b := q.back counted_building a
        exact ⟨(sameData b.2).1, .inr b.1⟩
    rw [old.1]
    exact sum_cnt_back back (inv.counted x old.2)
  have covered : ∀ x, IsCfg pid c' x → ∃ L : List Pubkey, L.Nodup ∧ wr c' x ≤ (L.map (rsv pid c' x)).sum := by
    intro x a
    by_cases xg : x = g
    · exact ⟨[], List.nodup_nil, by rw [xg, empty]; exact Nat.zero_le _⟩
    have old : configAt c' x = configAt c x ∧ IsCfg pid c x := by
      have q := others x xg
      rcases a with a | a
      · have b := q.back counted_config a
        exact ⟨(sameData b.2).1, .inl b.1⟩
      · have b := q.back counted_building a
        exact ⟨(sameData b.2).1, .inr b.1⟩
    refine cov_mono (by unfold wr; rw [old.1]) (fun k => rsv_mono fun is => ?_) (inv.covered x old.2)
    have kg : k ≠ g := fun same => by
      have r : Rec pid c g IncentiveTarget.size TARGET := same ▸ is
      exact absurd (r.size_of fresh) (by decide)
    exact ⟨((others k kg).keep counted_target is).1, (sameData ((others k kg).keep counted_target is).2.1).2.1⟩
  refine ⟨fun k a => ?_, fun k a => ?_, fun k a => ?_, fun x a => ?_, fun x e L nodup here => ?_, bounds,
    counted, covered⟩
  · by_cases kg : k = g
    · exact kg ▸ lamports
    have q := others k kg
    have old : ∀ size tag, Counted size tag → Rec pid c' k size tag → (Rec pid c k size tag →
        IsCfg pid c k ∨ IsTarget pid c k) → (c'.acctOrEmpty k).lamports ≠ 0 := fun size tag counted r is_ =>
      (q.keep counted (q.back counted r).1).2.2 (inv.alive k (is_ (q.back counted r).1))
    rcases a with (a | a) | a
    · exact old _ _ counted_config a fun r => .inl (.inl r)
    · exact old _ _ counted_building a fun r => .inl (.inr r)
    · exact old _ _ counted_target a .inr
  · obtain ⟨old, same⟩ := poolBack k a
    obtain ⟨config, past, paid, backed, born⟩ := inv.pool k old
    obtain ⟨config', cfgSame⟩ := cfgKeep _ config
    have when_ : epochNow c' (poolAt c k).cfg = epochNow c (poolAt c k).cfg := by
      unfold epochNow
      rw [slot, cfgSame]
    refine ⟨same ▸ config', same ▸ when_ ▸ past, same ▸ paid, ?_, ?born⟩
    case born =>
      rw [same, cfgSame, slot]
      exact born
    rw [same]
    intro current cap
    obtain ⟨there, tcfg, bound⟩ := backed (current.trans when_) cap
    have kg : (poolAt c k).target ≠ g := fun eq => by
      have t : IsTarget pid c g := eq ▸ there
      exact absurd (t.size_of fresh) (by decide)
    have kept := (others _ kg).keep counted_target there
    have target := (sameData kept.2.1).2.1
    refine ⟨kept.1, target ▸ tcfg, ?_⟩
    unfold weightAt
    rw [cfgSame, target]
    exact bound
  · obtain ⟨old, same, -⟩ := targetBack k a
    rw [same]
    exact cfgOn _ (inv.target k old)
  · by_cases xg : x = g
    · have none' : wr c' x = 0 := xg ▸ empty
      refine ⟨fun L _ => ?_, by rw [none']; exact Nat.zero_le _⟩
      have none : ∀ k ∈ L, rsv pid c' x k ≤ 0 := fun k _ => by
        unfold rsv
        rw [ite_eq_right]
        · exact Nat.le_refl _
        rintro ⟨a, mine⟩
        obtain ⟨old, same, -⟩ := targetBack k a
        have cfg := inv.target k old
        rw [← same, mine] at cfg
        exact gCfg (xg ▸ cfg)
      have zeros : ∀ M : List Pubkey, (M.map fun _ => 0).sum = 0 := fun M => by
        induction M with
        | nil => rfl
        | cons _ _ ih => simpa using ih
      rw [none']
      exact Nat.le_trans (sum_le_sum (g := fun _ => 0) L none) (Nat.le_of_eq (zeros L))
    have q := others x xg
    have old : IsCfg pid c x ∧ configAt c' x = configAt c x := by
      rcases a with a | a
      · have b := q.back counted_config a
        exact ⟨.inl b.1, (sameData b.2).1⟩
      · have b := q.back counted_building a
        exact ⟨.inr b.1, (sameData b.2).1⟩
    have width : wr c' x = wr c x := by unfold wr; rw [old.2]
    obtain ⟨sum, atMost⟩ := inv.reserve x old.1
    refine ⟨fun L nodup => ?_, width ▸ atMost⟩
    rw [width]
    refine Nat.le_trans (sum_le_sum L fun k _ => ?_) (sum L nodup)
    unfold rsv
    by_cases there : IsTarget pid c' k ∧ (targetAt c' k).cfg = x
    · obtain ⟨was, same, -⟩ := targetBack k there.1
      rw [ite_eq_left there, ite_eq_left (c := IsTarget pid c k ∧ (targetAt c k).cfg = x) ⟨was, same ▸ there.2⟩, same]
      exact Nat.le_refl _
    · rw [ite_eq_right there]
      exact Nat.zero_le _
  · have old : ∀ k ∈ L, IsPool pid c k ∧ (poolAt c k).cfg = x ∧ (poolAt c k).epoch = e := fun k listed => by
      obtain ⟨a, cfg, epoch⟩ := here k listed
      obtain ⟨b, same⟩ := poolBack k a
      exact ⟨b, same ▸ cfg, same ▸ epoch⟩
    have caps : (L.map fun k => (poolAt c' k).epochMintCap.toNat) = L.map fun k => (poolAt c k).epochMintCap.toNat :=
      List.map_congr_left fun k listed => by rw [(poolBack k (here k listed).1).2]
    rw [caps]
    cases L with
    | nil => exact Nat.zero_le _
    | cons first rest =>
      obtain ⟨b, mine, -⟩ := old first List.mem_cons_self
      have act := (inv.pool first b).config
      rw [mine] at act
      rw [(cfgKeep x act).2]
      exact inv.within x e _ nodup old

/-! ### A pool that is opened or claimed from -/

/-- Two pools of one target and one epoch are one. -/
def OnePool (pid : Pubkey) (c : Chain) : Prop := ∀ a b, IsPool pid c a → IsPool pid c b →
  (poolAt c a).target = (poolAt c b).target → (poolAt c a).epoch = (poolAt c b).epoch → a = b

/-- An instruction that writes no config or target keeps everything but what it says about the pool `p`. -/
theorem keeps_pool {pid : Pubkey} {c c' : Chain} {p : Pubkey} (slot : c'.slot = c.slot)
    (others : ∀ k, k ≠ p → Quiet pid c c' k) (apart : ¬IsCfg pid c p ∧ ¬IsTarget pid c p)
    (is : IsPool pid c' p) (one : OnePool pid c') (fine : EpochInv pid c → PoolFine pid c' p)
    (cap : IsPool pid c p → (poolAt c' p).cfg = (poolAt c p).cfg ∧ (poolAt c' p).epoch = (poolAt c p).epoch ∧
      (poolAt c' p).epochMintCap = (poolAt c p).epochMintCap)
    (opened : ¬IsPool pid c p → (poolAt c' p).epoch.toNat = epochNow c' (poolAt c' p).cfg)
    (inv : EpochInv pid c) : EpochInv pid c' := by
  have pCfg' : ¬IsCfg pid c' p := fun a => cfg_not_pool a is
  have pTarget' : ¬IsTarget pid c' p := fun a => target_not_pool a is
  have cfgKeep (x : Pubkey) (a : Active pid c x) : Active pid c' x ∧ configAt c' x = configAt c x := by
    have kept := (others x fun same => apart.1 (same ▸ .inl a)).keep counted_config a
    exact ⟨kept.1, (sameData kept.2.1).1⟩
  have cfgOn (x : Pubkey) (a : IsCfg pid c x) : IsCfg pid c' x := by
    have ne : x ≠ p := fun same => apart.1 (same ▸ a)
    rcases a with a | a
    · exact .inl ((others x ne).keep counted_config a).1
    · exact .inr ((others x ne).keep counted_building a).1
  have targetKeep (k : Pubkey) (a : IsTarget pid c k) : IsTarget pid c' k ∧ targetAt c' k = targetAt c k := by
    have kept := (others k fun same => apart.2 (same ▸ a)).keep counted_target a
    exact ⟨kept.1, (sameData kept.2.1).2.1⟩
  have targetBack (k : Pubkey) (a : IsTarget pid c' k) : IsTarget pid c k ∧ targetAt c' k = targetAt c k := by
    have b := (others k fun same => pTarget' (same ▸ a)).back counted_target a
    exact ⟨b.1, (sameData b.2).2.1⟩
  have cfgBack (x : Pubkey) (a : IsCfg pid c' x) : IsCfg pid c x ∧ configAt c' x = configAt c x := by
    have q := others x fun same => pCfg' (same ▸ a)
    rcases a with a | a
    · have b := q.back counted_config a
      exact ⟨.inl b.1, (sameData b.2).1⟩
    · have b := q.back counted_building a
      exact ⟨.inr b.1, (sameData b.2).1⟩
  have pools : ∀ k, IsPool pid c' k → PoolFine pid c' k := by
    intro k a
    by_cases kp : k = p
    · exact kp ▸ fine inv
    have b := (others k kp).back counted_pool a
    have same := (sameData b.2).2.2
    obtain ⟨config, past, paid, backed, born⟩ := inv.pool k b.1
    obtain ⟨config', cfgSame⟩ := cfgKeep _ config
    have when_ : epochNow c' (poolAt c k).cfg = epochNow c (poolAt c k).cfg := by
      unfold epochNow
      rw [slot, cfgSame]
    refine ⟨same ▸ config', same ▸ when_ ▸ past, same ▸ paid, ?_, ?born⟩
    case born =>
      rw [same, cfgSame, slot]
      exact born
    rw [same]
    intro current positive
    obtain ⟨there, tcfg, bound⟩ := backed (current.trans when_) positive
    obtain ⟨there', target⟩ := targetKeep _ there
    refine ⟨there', target ▸ tcfg, ?_⟩
    unfold weightAt
    rw [cfgSame, target]
    exact bound
  have reserve : ∀ x, IsCfg pid c' x →
      (∀ L : List Pubkey, L.Nodup → (L.map (rsv pid c' x)).sum ≤ wr c' x) ∧ wr c' x ≤ FULL := by
    intro x a
    obtain ⟨old, same⟩ := cfgBack x a
    have width : wr c' x = wr c x := by unfold wr; rw [same]
    obtain ⟨sum, atMost⟩ := inv.reserve x old
    refine ⟨fun L nodup => ?_, width ▸ atMost⟩
    rw [width]
    refine Nat.le_trans (sum_le_sum L fun k _ => ?_) (sum L nodup)
    unfold rsv
    by_cases there : IsTarget pid c' k ∧ (targetAt c' k).cfg = x
    · obtain ⟨was, target⟩ := targetBack k there.1
      rw [ite_eq_left there, ite_eq_left (c := IsTarget pid c k ∧ (targetAt c k).cfg = x) ⟨was, target ▸
        there.2⟩, target]
      exact Nat.le_refl _
    · rw [ite_eq_right there]
      exact Nat.zero_le _
  have bounds : ∀ x, IsCfg pid c' x → Bounded (configAt c' x) := fun x a => by
    obtain ⟨old, same⟩ := cfgBack x a
    rw [same]
    exact inv.bounds x old
  have counted : ∀ x, IsCfg pid c' x → ∀ L : List Pubkey, L.Nodup →
      (L.map (cnt pid c' x)).sum ≤ (configAt c' x).targetCount.toNat := by
    intro x a
    obtain ⟨old, same⟩ := cfgBack x a
    rw [same]
    exact sum_cnt_back targetBack (inv.counted x old)
  have covered : ∀ x, IsCfg pid c' x → ∃ L : List Pubkey, L.Nodup ∧ wr c' x ≤ (L.map (rsv pid c' x)).sum := by
    intro x a
    obtain ⟨old, same⟩ := cfgBack x a
    exact cov_mono (by unfold wr; rw [same]) (fun k => rsv_mono (targetKeep k)) (inv.covered x old)
  refine ⟨fun k a => ?_, pools, fun k a => ?_, reserve, fun x e L nodup here => ?_, bounds, counted, covered⟩
  · have kp : k ≠ p := fun same => a.elim (fun a => pCfg' (same ▸ a)) (fun a => pTarget' (same ▸ a))
    have q := others k kp
    have old : ∀ size tag, Counted size tag → Rec pid c' k size tag → (Rec pid c k size tag →
        IsCfg pid c k ∨ IsTarget pid c k) → (c'.acctOrEmpty k).lamports ≠ 0 := fun size tag counted r is_ =>
      (q.keep counted (q.back counted r).1).2.2 (inv.alive k (is_ (q.back counted r).1))
    rcases a with (a | a) | a
    · exact old _ _ counted_config a fun r => .inl (.inl r)
    · exact old _ _ counted_building a fun r => .inl (.inr r)
    · exact old _ _ counted_target a .inr
  · obtain ⟨old, same⟩ := targetBack k a
    rw [same]
    exact cfgOn _ (inv.target k old)
  · cases L with
    | nil => exact Nat.zero_le _
    | cons first rest =>
    have activeAll : Active pid c' x := by
      obtain ⟨a, cfg, -⟩ := here first List.mem_cons_self
      exact cfg ▸ (pools first a).config
    have activeWas : Active pid c x := by
      have b := (cfgBack x (.inl activeAll)).1
      rcases b with b | b
      · exact b
      · have q := others x fun same => pCfg' (same ▸ .inl activeAll)
        exact absurd ((q.keep counted_building b).1.2.2.symm.trans activeAll.2.2) (by decide)
    have schedule : configAt c' x = configAt c x := (cfgKeep x activeWas).2
    by_cases new : p ∈ first :: rest ∧ ¬IsPool pid c p
    · have mine := here p new.1
      have current : e.toNat = epochNow c' x := by
        rw [← mine.2.2, ← mine.2.1]
        exact opened new.2
      exact running x e activeAll current pools (reserve x (.inl activeAll)) one _ nodup here
    have old : ∀ k ∈ first :: rest, IsPool pid c k ∧ (poolAt c' k).epochMintCap = (poolAt c k).epochMintCap ∧
        (poolAt c k).cfg = x ∧ (poolAt c k).epoch = e := fun k listed => by
      obtain ⟨a, cfg, epoch⟩ := here k listed
      by_cases kp : k = p
      · have was : IsPool pid c p := Classical.byContradiction fun none => new ⟨kp ▸ listed, none⟩
        obtain ⟨c₁, e₁, m₁⟩ := cap was
        subst kp
        exact ⟨was, m₁, c₁ ▸ cfg, e₁ ▸ epoch⟩
      · have b := (others k kp).back counted_pool a
        have same := (sameData b.2).2.2
        exact ⟨b.1, by rw [same], same ▸ cfg, same ▸ epoch⟩
    have caps : ((first :: rest).map fun k => (poolAt c' k).epochMintCap.toNat) =
        (first :: rest).map fun k => (poolAt c k).epochMintCap.toNat :=
      List.map_congr_left fun k listed => by rw [(old k listed).2.1]
    rw [caps, schedule]
    exact inv.within x e _ nodup fun k listed => ⟨(old k listed).1, (old k listed).2.2⟩

/-! ### A new rate, or its veto -/

theorem keeps_rate {pid : Pubkey} {c c' : Chain} {g : Pubkey} (slot : c'.slot = c.slot)
    (others : ∀ k, k ≠ g → Quiet pid c c' k) (was : Active pid c g) (is : Active pid c' g)
    (lamports : (c'.acctOrEmpty g).lamports ≠ 0) (same : SameSchedule (configAt c g) (configAt c' g))
    (width : wr c' g = wr c g)
    (rate : rateIn (configAt c' g) (epochNow c g) = rateIn (configAt c g) (epochNow c g))
    (bounded : Bounded (configAt c g) → Bounded (configAt c' g))
    (count : (configAt c' g).targetCount = (configAt c g).targetCount)
    (inv : EpochInv pid c) : EpochInv pid c' := by
  have gCfg : IsCfg pid c g := .inl was
  have gCfg' : IsCfg pid c' g := .inl is
  have poolBack (k : Pubkey) (a : IsPool pid c' k) : IsPool pid c k ∧ poolAt c' k = poolAt c k := by
    have b := (others k fun eq => cfg_not_pool gCfg' (eq ▸ a)).back counted_pool a
    exact ⟨b.1, (sameData b.2).2.2⟩
  have targetBack (k : Pubkey) (a : IsTarget pid c' k) : IsTarget pid c k ∧ targetAt c' k = targetAt c k := by
    have b := (others k fun eq => cfg_not_target gCfg' (eq ▸ a)).back counted_target a
    exact ⟨b.1, (sameData b.2).2.1⟩
  have targetKeep (k : Pubkey) (a : IsTarget pid c k) : IsTarget pid c' k ∧ targetAt c' k = targetAt c k := by
    have kept := (others k fun eq => cfg_not_target gCfg (eq ▸ a)).keep counted_target a
    exact ⟨kept.1, (sameData kept.2.1).2.1⟩
  have cfgKeep (x : Pubkey) (a : Active pid c x) : Active pid c' x ∧ SameSchedule (configAt c x) (configAt c' x) ∧
      rateIn (configAt c' x) (epochNow c x) = rateIn (configAt c x) (epochNow c x) := by
    by_cases xg : x = g
    · subst xg
      exact ⟨is, same, rate⟩
    have kept := (others x xg).keep counted_config a
    exact ⟨kept.1, (sameData kept.2.1).1 ▸ SameSchedule.refl _, by rw [(sameData kept.2.1).1]⟩
  have now (x : Pubkey) (a : Active pid c x) : epochNow c' x = epochNow c x := by
    unfold epochNow
    rw [slot]
    exact (cfgKeep x a).2.1.epochAt _
  have cfgOn (x : Pubkey) (a : IsCfg pid c x) : IsCfg pid c' x := by
    by_cases xg : x = g
    · exact xg ▸ gCfg'
    rcases a with a | a
    · exact .inl ((others x xg).keep counted_config a).1
    · exact .inr ((others x xg).keep counted_building a).1
  have rsvLe (x k : Pubkey) : rsv pid c' x k ≤ rsv pid c x k := by
    unfold rsv
    by_cases there : IsTarget pid c' k ∧ (targetAt c' k).cfg = x
    · obtain ⟨old, eq⟩ := targetBack k there.1
      rw [ite_eq_left there, ite_eq_left (c := IsTarget pid c k ∧ (targetAt c k).cfg = x) ⟨old, eq ▸ there.2⟩, eq]
      exact Nat.le_refl _
    · rw [ite_eq_right there]
      exact Nat.zero_le _
  have bounds : ∀ x, IsCfg pid c' x → Bounded (configAt c' x) := by
    intro x a
    by_cases xg : x = g
    · subst xg
      exact bounded (inv.bounds x gCfg)
    · have old : configAt c' x = configAt c x ∧ IsCfg pid c x := by
        have q := others x xg
        rcases a with a | a
        · have b := q.back counted_config a
          exact ⟨(sameData b.2).1, .inl b.1⟩
        · have b := q.back counted_building a
          exact ⟨(sameData b.2).1, .inr b.1⟩
      rw [old.1]
      exact inv.bounds x old.2
  have counted : ∀ x, IsCfg pid c' x → ∀ L : List Pubkey, L.Nodup →
      (L.map (cnt pid c' x)).sum ≤ (configAt c' x).targetCount.toNat := by
    intro x a
    by_cases xg : x = g
    · rw [xg, count]
      exact sum_cnt_back targetBack (inv.counted g gCfg)
    have old : configAt c' x = configAt c x ∧ IsCfg pid c x := by
      have q := others x xg
      rcases a with a | a
      · have b := q.back counted_config a
        exact ⟨(sameData b.2).1, .inl b.1⟩
      · have b := q.back counted_building a
        exact ⟨(sameData b.2).1, .inr b.1⟩
    rw [old.1]
    exact sum_cnt_back targetBack (inv.counted x old.2)
  have covered : ∀ x, IsCfg pid c' x → ∃ L : List Pubkey, L.Nodup ∧ wr c' x ≤ (L.map (rsv pid c' x)).sum := by
    intro x a
    have old : IsCfg pid c x ∧ wr c' x = wr c x := by
      by_cases xg : x = g
      · exact xg ▸ ⟨gCfg, width⟩
      have q := others x xg
      rcases a with a | a
      · have b := q.back counted_config a
        exact ⟨.inl b.1, by unfold wr; rw [(sameData b.2).1]⟩
      · have b := q.back counted_building a
        exact ⟨.inr b.1, by unfold wr; rw [(sameData b.2).1]⟩
    exact cov_mono old.2 (fun k => rsv_mono (targetKeep k)) (inv.covered x old.1)
  refine ⟨fun k a => ?_, fun k a => ?_, fun k a => ?_, fun x a => ?_, fun x e L nodup here => ?_, bounds,
    counted, covered⟩
  · by_cases kg : k = g
    · exact kg ▸ lamports
    have q := others k kg
    have old : ∀ size tag, Counted size tag → Rec pid c' k size tag → (Rec pid c k size tag →
        IsCfg pid c k ∨ IsTarget pid c k) → (c'.acctOrEmpty k).lamports ≠ 0 := fun size tag counted r is_ =>
      (q.keep counted (q.back counted r).1).2.2 (inv.alive k (is_ (q.back counted r).1))
    rcases a with (a | a) | a
    · exact old _ _ counted_config a fun r => .inl (.inl r)
    · exact old _ _ counted_building a fun r => .inl (.inr r)
    · exact old _ _ counted_target a .inr
  · obtain ⟨old, eq⟩ := poolBack k a
    obtain ⟨config, past, paid, backed, born⟩ := inv.pool k old
    obtain ⟨config', schedule, rated⟩ := cfgKeep _ config
    have when_ := now _ config
    refine ⟨eq ▸ config', eq ▸ when_ ▸ past, eq ▸ paid, ?_, ?born⟩
    case born =>
      rw [eq, schedule.2.2.2.2, slot]
      exact born
    rw [eq]
    intro current cap
    obtain ⟨there, tcfg, bound⟩ := backed (current.trans when_) cap
    obtain ⟨there', target⟩ := targetKeep _ there
    refine ⟨there', target ▸ tcfg, ?_⟩
    have at_ := current.trans when_
    unfold budget weightAt
    rw [schedule.scheduled, target, at_, rated, ← at_]
    exact bound
  · obtain ⟨old, eq⟩ := targetBack k a
    rw [eq]
    exact cfgOn _ (inv.target k old)
  · have old : IsCfg pid c x ∧ wr c' x = wr c x := by
      by_cases xg : x = g
      · exact xg ▸ ⟨gCfg, width⟩
      have q := others x xg
      rcases a with a | a
      · have b := q.back counted_config a
        exact ⟨.inl b.1, by unfold wr; rw [(sameData b.2).1]⟩
      · have b := q.back counted_building a
        exact ⟨.inr b.1, by unfold wr; rw [(sameData b.2).1]⟩
    obtain ⟨sum, atMost⟩ := inv.reserve x old.1
    refine ⟨fun L nodup => ?_, old.2 ▸ atMost⟩
    rw [old.2]
    exact Nat.le_trans (sum_le_sum L fun k _ => rsvLe x k) (sum L nodup)
  · have old : ∀ k ∈ L, IsPool pid c k ∧ (poolAt c k).cfg = x ∧ (poolAt c k).epoch = e := fun k listed => by
      obtain ⟨a, cfg, epoch⟩ := here k listed
      obtain ⟨b, eq⟩ := poolBack k a
      exact ⟨b, eq ▸ cfg, eq ▸ epoch⟩
    have caps : (L.map fun k => (poolAt c' k).epochMintCap.toNat) = L.map fun k => (poolAt c k).epochMintCap.toNat :=
      List.map_congr_left fun k listed => by rw [(poolBack k (here k listed).1).2]
    rw [caps]
    cases L with
    | nil => exact Nat.zero_le _
    | cons first rest =>
      obtain ⟨b, mine, -⟩ := old first List.mem_cons_self
      have act := (inv.pool first b).config
      rw [mine] at act
      rw [(cfgKeep x act).2.1.scheduled]
      exact inv.within x e _ nodup old

end Percolator.Incentives
