import Percolator.Core.Proofs.History

/-!
# A whole history

Along every history the DEX stays numbered and `Sane`, if each operation shows `SaneOpStep` (`opsStep_of`). Then:
a market's rules never change (2a), a new market has a new number (2c), and whoever names a DEX names a real one.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Never

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Never

/-! ### Histories -/

theorem path_append {R : Chain → TxEntry → Chain → Prop} {a b c : Chain} {es fs : List TxEntry}
    (first : HistoryPath R a es b) (second : HistoryPath R b fs c) : HistoryPath R a (es ++ fs) c := by
  induction first with
  | nil => exact second
  | entry step _ ih => exact .entry step (ih second)
  | reap _ ih => exact .reap (ih second)
  | time slot accts _ ih => exact .time slot accts (ih second)

theorem reached_entry {dep : Deployment} {a b : Chain} {e : TxEntry} (before : Reached Percolator.Core.program dep a)
    (one : EntryStep dep a e b) : Reached Percolator.Core.program dep b :=
  let ⟨entry, ne, c₀, _, fresh, path⟩ := before
  ⟨entry, ne, c₀, _, fresh, path_append path (.entry one (.nil _))⟩

theorem reached_reap {dep : Deployment} {a : Chain} (before : Reached Percolator.Core.program dep a) :
    Reached Percolator.Core.program dep (reapZeroLamportAccounts a) :=
  let ⟨entry, ne, c₀, _, fresh, path⟩ := before
  ⟨entry, ne, c₀, _, fresh, path_append path (.reap (.nil _))⟩

theorem reached_time {dep : Deployment} {a b : Chain} (before : Reached Percolator.Core.program dep a)
    (slot : a.slot.toNat ≤ b.slot.toNat) (accts : b.accts = a.accts) : Reached Percolator.Core.program dep b :=
  let ⟨entry, ne, c₀, _, fresh, path⟩ := before
  ⟨entry, ne, c₀, _, fresh, path_append path (.time slot accts (.nil _))⟩

private theorem along_sane (ops : OpsStep) {dep : Deployment} {Inv : Chain → Prop} {c c' : Chain} {es : List TxEntry}
    (path : HistoryPath (EntryStep dep) c es c') (reached : Reached Percolator.Core.program dep c)
    (numbered : Numbered c dep.progId) (sane : ∀ dex, Positions.Sane c dep.progId dex) (start : Inv c)
    (keeps : ∀ a b, Reached Percolator.Core.program dep a → Numbered a dep.progId → Step dep.progId a b →
      (Quiet dep.progId a b ∨ ∃ metas sg data calls, TxEntry.ours metas sg data calls ∈ es ∧
        EntryStep dep a (.ours metas sg data calls) b) → Inv a → Inv b) :
    Numbered c' dep.progId ∧ Inv c' ∧ ∀ dex, Positions.Sane c' dep.progId dex := by
  have next : ∀ a b, Numbered a dep.progId → Step dep.progId a b → Numbered b dep.progId := by
    intro a b numbered step
    have dex : ∀ d, DexOf b dep.progId d → (b.acctOrEmpty d).lamports ≠ 0 ∧ (dexAt b d).nextMarketId ≠ 0 := by
      intro d is
      refine (step.fresh d is).elim (fun was => ?_) id
      have old := numbered.dexes d was
      obtain ⟨now, up⟩ := step.dexes d ⟨was, old.1⟩
      refine ⟨now.2, fun zero => old.2 ?_⟩
      rw [zero] at up
      exact UInt64.le_zero_iff.mp up
    refine ⟨dex, fun d k is => ?_, fun d k is =>
      (step.dexes d ((step.portfolios d k is).elim (numbered.portfolios d k) id)).1⟩
    rcases step.markets d k is with ⟨was, rules⟩ | ⟨live, above, below⟩
    · obtain ⟨live, below, named⟩ := numbered.markets d k was
      obtain ⟨now, up⟩ := step.dexes d live
      rw [counters_number rules]
      exact ⟨now, UInt64.lt_of_lt_of_le below up, named⟩
    · refine ⟨(step.dexes d live).1, below, fun zero => (numbered.dexes d live.1).2 ?_⟩
      rw [zero] at above
      exact UInt64.le_zero_iff.mp above
  have ours : dep.progId ≠ Pubkey.zero := reached.2.1
  induction path with
  | nil => exact ⟨numbered, start, sane⟩
  | @entry a b _ e rest one _ ih =>
    have both : Step dep.progId a b ∧ ∀ dex, Positions.Sane b dep.progId dex := by
      cases e with
      | ours metas sg data calls => exact ops dep a b metas sg data calls reached numbered sane one
      | other p => exact ⟨other_step ours one, fun dex => sane_quiet (quiet_other ours one) (sane dex)
        (Nat.le_of_eq (congrArg UInt64.toNat one.slot_eq).symm)⟩
    have step := both.1
    have what : Quiet dep.progId a b ∨ ∃ metas sg data calls,
        TxEntry.ours metas sg data calls ∈ e :: rest ∧ EntryStep dep a (.ours metas sg data calls) b := by
      cases e with
      | ours metas sg data calls => exact .inr ⟨metas, sg, data, calls, List.mem_cons_self, one⟩
      | other p => exact .inl (quiet_other ours one)
    have now := keeps _ _ reached numbered step what start
    obtain ⟨entry, ne, c₀, history, fresh, before⟩ := reached
    exact ih ⟨entry, ne, c₀, _, fresh, path_append before (.entry one (.nil _))⟩ (next _ _ numbered step) both.2 now
      fun a b r n st q => keeps a b r n st (q.imp_right fun ⟨m, s, d, l, inside, x⟩ =>
        ⟨m, s, d, l, List.mem_cons_of_mem _ inside, x⟩)
  | @reap a _ _ _ ih =>
    have step : Step dep.progId a (reapZeroLamportAccounts a) := step_reap ours
    have now := keeps _ _ reached numbered step (.inl (quiet_reap ours)) start
    obtain ⟨entry, ne, c₀, history, fresh, before⟩ := reached
    exact ih ⟨entry, ne, c₀, _, fresh, path_append before (.reap (.nil _))⟩ (next _ _ numbered step)
      (fun dex => sane_quiet (quiet_reap ours) (sane dex) (Nat.le_refl _)) now keeps
  | @time a b _ _ slot accts _ ih =>
    have step : Step dep.progId a b := step_time accts
    have now := keeps _ _ reached numbered step (.inl (quiet_time accts)) start
    obtain ⟨entry, ne, c₀, history, fresh, before⟩ := reached
    exact ih ⟨entry, ne, c₀, _, fresh, path_append before (.time slot accts (.nil _))⟩ (next _ _ numbered step)
      (fun dex => sane_quiet (quiet_time accts) (sane dex) slot) now keeps

/-- Every market of a reached chain is numbered, and every DEX is sane. -/
theorem reached_sane (ops : OpsStep) {dep : Deployment} {c : Chain}
    (reached : Reached Percolator.Core.program dep c) :
    Numbered c dep.progId ∧ ∀ dex, Positions.Sane c dep.progId dex := by
  obtain ⟨entry, ne, c₀, history, fresh, path⟩ := reached
  have start : Reached Percolator.Core.program dep c₀ := ⟨entry, ne, c₀, [], fresh, .nil _⟩
  have numbered : Numbered c₀ dep.progId :=
    ⟨fun d is => absurd is.1 (fresh.unowned d), fun _ k is => absurd is.1 (fresh.unowned k), fun _ k is => absurd is.1 (fresh.unowned k)⟩
  have sane : ∀ dex, Positions.Sane c₀ dep.progId dex := fun dex =>
    ⟨fun _ _ _ k is => absurd is.1 (fresh.unowned k), fun p is => absurd is.1 (fresh.unowned p), fun k is => absurd is.1 (fresh.unowned k),
      fun k is => absurd (is.elim (·.2.1) (·.elim (·.1) (·.1))) (fresh.unowned k)⟩
  have done := along_sane ops (Inv := fun _ => True) path start numbered sane trivial fun _ _ _ _ _ _ _ => trivial
  exact ⟨done.1, done.2.2⟩

/-- What every step keeps holds at the end of a path that starts on a reached chain with numbered markets. A step is
    a call of this program, or `Quiet`. -/
theorem along (ops : OpsStep) {dep : Deployment} {Inv : Chain → Prop} {c c' : Chain} {es : List TxEntry}
    (path : HistoryPath (EntryStep dep) c es c') (reached : Reached Percolator.Core.program dep c)
    (numbered : Numbered c dep.progId) (start : Inv c)
    (keeps : ∀ a b, Reached Percolator.Core.program dep a → Numbered a dep.progId → Step dep.progId a b →
      (Quiet dep.progId a b ∨ ∃ metas sg data calls, TxEntry.ours metas sg data calls ∈ es ∧
        EntryStep dep a (.ours metas sg data calls) b) → Inv a → Inv b) :
    Numbered c' dep.progId ∧ Inv c' := by
  have done := along_sane ops path reached numbered (reached_sane ops reached).2 start keeps
  exact ⟨done.1, done.2.1⟩

/-- Every market of a reached chain is numbered. -/
theorem reached_numbered (ops : OpsStep) {dep : Deployment} {c : Chain}
    (reached : Reached Percolator.Core.program dep c) : Numbered c dep.progId :=
  (reached_sane ops reached).1

/-- **2a**, from the list of operations. -/
theorem rulesNeverChange (ops : OpsStep) : RulesNeverChange := by
  intro dep d k c c' reached was ⟨between, path⟩ is same
  have numbered := reached_numbered ops reached
  obtain ⟨live, below, -⟩ := numbered.markets d k was
  let first := marketAt c k
  have end_ := along ops (Inv := fun x => LiveDex x dep.progId d ∧ first.marketId < (dexAt x d).nextMarketId ∧
      (MarketOf x dep.progId d k → OnlyMarketCounters first (marketAt x k) ∨
        first.marketId < (marketAt x k).marketId))
    path reached numbered ⟨live, below, fun _ => .inl (counters_refl _)⟩ (by
      intro a b _ numbered step _ ⟨live, below, market⟩
      obtain ⟨now, up⟩ := step.dexes d live
      refine ⟨now, UInt64.lt_of_lt_of_le below up, fun is => ?_⟩
      rcases step.markets d k is with ⟨was, rules⟩ | ⟨_, fresh, _⟩
      · rcases market was with kept | later
        · exact .inl (counters_trans kept rules)
        · rw [counters_number rules]
          exact .inr later
      · exact .inr (UInt64.lt_of_lt_of_le below fresh))
  rcases end_.2.2.2 is with kept | later
  · exact kept
  · rw [same] at later
    exact absurd later (UInt64.lt_irrefl _)

/-- **2c**, from the list of operations. -/
theorem numbersAreNew (ops : OpsStep) : NumbersAreNew := by
  intro dep d k c c' e ⟨reached, _, one⟩ before after
  have step : Step dep.progId c c' := by
    cases e with
    | ours metas sg data calls =>
      have all := reached_sane ops reached
      exact (ops dep c c' metas sg data calls reached all.1 all.2 one).1
    | other p => exact other_step reached.2.1 one
  rcases step.markets d k after with ⟨was, _⟩ | ⟨_, above, below⟩
  · exact absurd was before
  · exact ⟨above, below⟩

/-- **Whoever names a DEX names a real one**, from the list of operations. -/
theorem namedDexIsReal (ops : OpsStep) {dep : Deployment} {c : Chain}
    (reached : Reached Percolator.Core.program dep c) {dex k : Pubkey}
    (names : MarketOf c dep.progId dex k ∨ PortfolioOf c dep.progId dex k) :
    IsRecord (c.acctOrEmpty dex) dep.progId Rec.Dex.size Rec.Dex.marker := by
  have numbered := reached_numbered ops reached
  have live : LiveDex c dep.progId dex :=
    names.elim (fun is => (numbered.markets _ _ is).1) (numbered.portfolios _ _)
  obtain ⟨⟨owner, size, magic⟩, funded⟩ := live
  exact ⟨funded, owner, size, magic.trans (by decide)⟩

/-- So an address that is no DEX yet is named by nobody: the premise of `InitDex.StartsBacked`. `Rec.Dex.size` is the
    size that `DexOf` has today; it becomes `Rec.Dex.size` together with `DexOf`. -/
theorem nobody_names_a_new_dex (ops : OpsStep) {dep : Deployment} {c : Chain}
    (reached : Reached Percolator.Core.program dep c) {dex : Pubkey}
    (new : ¬ IsRecord (c.acctOrEmpty dex) dep.progId Rec.Dex.size Rec.Dex.marker) (k : Pubkey) :
    ¬ MarketOf c dep.progId dex k ∧ ¬ PortfolioOf c dep.progId dex k :=
  ⟨fun is => new (namedDexIsReal ops reached (.inl is)), fun is => new (namedDexIsReal ops reached (.inr is))⟩

/-- **2b**, from the list of operations. -/
theorem aDexStays (ops : OpsStep) : ADexStays := by
  intro dep d c c' e ⟨reached, was, step⟩
  have numbered := reached_numbered ops reached
  have live : LiveDex c dep.progId d := ⟨was, (numbered.dexes d was).1⟩
  have both : Step dep.progId c c' := by
    cases e with
    | ours metas sg data calls =>
      exact (ops dep c c' metas sg data calls reached numbered (reached_sane ops reached).2 step).1
    | other p => exact other_step reached.2.1 step
  obtain ⟨now, up⟩ := both.dexes d live
  exact ⟨now.1, now.2, both.keys d live, up⟩

end Percolator.Core.Proofs.Never
