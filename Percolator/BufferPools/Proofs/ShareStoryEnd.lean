import Percolator.Core.Proofs.StoryCrashEnd
import Percolator.BufferPools.Proofs.ShareFloor
import Percolator.BufferPools.Proofs.ShareStorySteps

/-!
# The premises of the page `ShareValue` hold together

One history of the real Core and the BufferPools program. Both pools of a market get a deposit. Then the price runs
away: the cross-margin buffer lends 713.822 for a gain, the bankruptcy buffer pays its 100 for a loss, the market is
resolved while 4.822 are still lent, and at last the System program adds a lamport to an account. For each sentence a
place in this history where all its premises hold, and where it has something to say.
-/
set_option autoImplicit false

namespace Percolator.BufferPools.Proofs.ShareStory
open LeanSVM LeanSVM.Verify Percolator Percolator.BufferPools.Audit
open Percolator.BufferPoolsModule (PoolKind)
open Percolator.BufferPoolsModule.Rec (Pool)
open Percolator.Core.Audit (marketAt MarketOf)
open Percolator.Core.Audit.Headline (crossMarginTotal)
open Percolator.Core.Proofs.Story
open Percolator.BufferPools.Audit.ShareValue

/-! ### An instruction of Core, seen from both programs -/

theorem turn_market (w : World) (m : Body) : Turns w { w with market := m }
    [(w.market.at_ market, m.at_ market)] := by differ
theorem turn_ann (w : World) (m a : Body) : Turns w { w with market := m, ann := a }
    [(w.market.at_ market, m.at_ market), (w.ann.at_ ann, a.at_ ann)] := by differ
theorem turn_bob (w : World) (m b : Body) : Turns w { w with market := m, bob := b }
    [(w.market.at_ market, m.at_ market), (w.bob.at_ bob, b.at_ bob)] := by differ
theorem turn_both (w : World) (m a b : Body) : Turns w { w with market := m, ann := a, bob := b }
    [(w.market.at_ market, m.at_ market), (w.ann.at_ ann, a.at_ ann), (w.bob.at_ bob, b.at_ bob)] := by differ

/-- Core runs once, and nobody signs for a pool. -/
def CoreStep (a b : World) : Prop := ∃ metas sg, (∀ k ∈ sg, k ≠ crossMarginBufferKey ∧ k ≠ bankruptcyBufferKey) ∧
  EntryStep poolsDep (chain a) (.other program) (chain b) ∧
  Step poolsDep dep (chain a) (.other program) [⟨chain a, chain b, metas, sg⟩] (chain b)

theorem core_step {a b : World} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {changes : List (ChainAcct × ChainAcct)} (step : Leads a metas sg ix b) (turns : Turns a b changes)
    (slot : b.slot = a.slot) (may : ∀ x ∈ changes, May program x.1 x.2)
    (unsigned : ∀ k ∈ sg, k ≠ crossMarginBufferKey ∧ k ≠ bankruptcyBufferKey) : CoreStep a b := by
  obtain ⟨calls, run⟩ := step
  have forUs := turns.stranger poolsDep program (by decide) (by decide) slot may
  refine ⟨metas, sg, unsigned, forUs, .core run (fun k member mine => ?_) (.entry forUs (.nil _)) ?_⟩
  · have mine : k = crossMarginBufferKey ∨ k = bankruptcyBufferKey := mine
    exact mine.elim (unsigned k member).1 (unsigned k member).2
  · intro metas sg data calls member
    cases List.mem_singleton.mp member

/-! ### Its steps -/

theorem step_priced : CoreStep nextSlot priced :=
  core_step to_priced (turn_market nextSlot _) rfl (by decide +kernel) (by decide)
theorem step_traded : CoreStep priced traded :=
  core_step to_traded (turn_both priced _ _ _) rfl (by decide +kernel) (by decide)
theorem step_nudged : CoreStep between nudged :=
  core_step to_nudged (turn_market between _) rfl (by decide +kernel) (by decide)
theorem step_first : CoreStep later (climbed 1010 1010 1080000) :=
  first_is ▸ core_step to_moved (turn_market later _) rfl (by decide +kernel) (by decide)
theorem step_second : CoreStep (climbed 1012 1010 1080000) (climbed 1012 1012 1144800) :=
  core_step to_second (turn_market _ _) rfl (by decide +kernel) (by decide)
theorem step_third : CoreStep (climbed 1014 1012 1144800) (climbed 1014 1014 1213488) :=
  core_step to_third (turn_market _ _) rfl (by decide +kernel) (by decide)
theorem step_fourth : CoreStep (climbed 1016 1014 1213488) (climbed 1016 1016 1286297) :=
  core_step to_fourth (turn_market _ _) rfl (by decide +kernel) (by decide)
theorem step_fifth : CoreStep (climbed 1018 1016 1286297) (climbed 1018 1018 1363474) :=
  core_step to_fifth (turn_market _ _) rfl (by decide +kernel) (by decide)
theorem step_sixth : CoreStep (climbed 1020 1018 1363474) (climbed 1020 1020 1445282) :=
  core_step to_sixth (turn_market _ _) rfl (by decide +kernel) (by decide)
theorem step_seventh : CoreStep (climbed 1022 1020 1445282) (climbed 1022 1022 1531998) :=
  core_step to_seventh (turn_market _ _) rfl (by decide +kernel) (by decide)
theorem step_eighth : CoreStep (climbed 1024 1022 1531998) (climbed 1024 1024 1623917) :=
  core_step to_eighth (turn_market _ _) rfl (by decide +kernel) (by decide)
theorem step_top : CoreStep (climbed 1026 1024 1623917) top :=
  core_step to_top (turn_market _ _) rfl (by decide +kernel) (by decide)
theorem step_lent : CoreStep top lent :=
  core_step to_lent (turn_ann top _ _) rfl (by decide +kernel) (by decide)
theorem step_broken : CoreStep lent broken :=
  core_step to_broken (turn_bob lent _ _) rfl (by decide +kernel) (by decide)
theorem step_cleared : CoreStep broken cleared :=
  core_step to_cleared (turn_ann broken _ _) rfl (by decide +kernel) (by decide)
/-- Core runs once, one slot later. -/
theorem step_ended : CoreStep slotAfter ended :=
  core_step to_ended (turn_market slotAfter _) rfl (by decide +kernel) (by decide)

/-- The System program adds a lamport to an account that has nothing to do with this. -/
def tipped : World := { ended with payer := { ended.payer with lamports := ended.payer.lamports + 1 } }

theorem tip (d : Deployment) (other : systemProgId ≠ d.progId) :
    EntryStep d (chain ended) (.other systemProgId) (chain tipped) := by
  have turns (w : World) (b : Body) : Turns w { w with payer := b } [(w.payer.at_ payer, b.at_ payer)] := by differ
  exact (turns ended _).stranger d _ other (by decide) rfl (by decide +kernel)

theorem third_step : Step poolsDep dep (chain ended) (.other systemProgId) [] (chain tipped) :=
  .third (tip poolsDep (by decide)) (tip dep (by decide))

/-! ### What is behind the pools -/

instance (p : Pool) (k : Pubkey) (c : Chain) : Decidable (PairedWith dep p k c) := by
  unfold PairedWith MarketOf
  infer_instance

/-- The bankruptcy buffer is the pool's before and after, and it does not get less. -/
def Full (a b : World) : Prop :=
  let p := poolAt (chain a) bankruptcyBufferKey
  PairedWith dep p bankruptcyBufferKey (chain a) ∧ PairedWith dep p bankruptcyBufferKey (chain b) ∧ p.poolKind ≠ 0 ∧
  (marketAt (chain a) p.market).bankruptcyBuffer ≤ (marketAt (chain b) p.market).bankruptcyBuffer

instance (a b : World) : Decidable (Full a b) := by
  unfold Full
  infer_instance

theorem backing_bankruptcyBuffer {p : Pool} {k : Pubkey} {c : Chain} (is : PairedWith dep p k c) (kind : p.poolKind ≠ 0)
    :
    backing dep p k c = (marketAt c p.market).bankruptcyBuffer.toNat := by
  unfold backing
  rw [ite_eq_right fun no => no is, ite_eq_right kind]

theorem backing_crossMarginBuffer {p : Pool} {k : Pubkey} {c : Chain} (is : PairedWith dep p k c) (kind : p.poolKind =
    0) :
    backing dep p k c = crossMarginTotal (marketAt c p.market) := by
  unfold backing
  rw [ite_eq_right fun no => no is, ite_eq_left kind]

/-! ### The ways of both programs -/

/-- A step in which Core takes nothing from the bankruptcy buffer without the pool: the premise of sentence 5. -/
def Kept (a : Chain) (e : TxEntry) (b : Chain) : Prop := ∃ runs, Step poolsDep dep a e runs b ∧ ∀ r ∈ runs,
  bankruptcyBufferKey ∉ r.signers → backing dep (poolAt a bankruptcyBufferKey) bankruptcyBufferKey r.before ≤
    backing dep (poolAt a bankruptcyBufferKey) bankruptcyBufferKey r.after

/-- One history for all: for the BufferPools program, for both, and for both with the bankruptcy buffer kept. -/
structure Went (a b : World) : Prop where
  ours : PoolsWay a b
  kept : ∃ es, HistoryPath Kept (chain a) es (chain b)

theorem Went.start (a : World) : Went a a := ⟨⟨_, .nil _⟩, _, .nil _⟩

theorem Went.then {a b c : World} (way : Went a b) (step : CoreStep b c) (full : Full b c) : Went a c := by
  obtain ⟨ours, es, kept⟩ := way
  obtain ⟨metas, sg, -, forUs, step⟩ := step
  obtain ⟨before, after, kind, more⟩ := full
  refine ⟨ours.then forUs, _, path_append kept (.entry ⟨_, step, fun r member _ => ?_⟩ (.nil _))⟩
  obtain rfl := List.mem_singleton.mp member
  rw [backing_bankruptcyBuffer before kind, backing_bankruptcyBuffer after kind]
  exact UInt64.le_iff_toNat_le.mp more

theorem Went.wait {a b c : World} (way : Went a b) (slot : b.slot.toNat ≤ c.slot.toNat)
    (same : allAccounts c = allAccounts b) : Went a c := by
  obtain ⟨⟨_, ours⟩, _, kept⟩ := way
  have accts : (chain c).accts = (chain b).accts := by
    unfold chain WitnessAuto.mkChain
    rw [same]
  exact ⟨⟨_, path_append ours (.time (c' := chain c) slot accts (.nil _))⟩,
    _, path_append kept (.time (c' := chain c) slot accts (.nil _))⟩

theorem went_halfway : Went bankruptcyBacked (climbed 1016 1016 1286297) := by
  have a := (((Went.start bankruptcyBacked).wait (c := nextSlot) (by decide) rfl).then step_priced (by decide +kernel)).then
    step_traded (by decide +kernel)
  have a' := (a.wait (c := between) (by decide) rfl).then step_nudged (by decide +kernel)
  have b := (a'.wait (c := later) (by decide) rfl).then step_first (by decide +kernel)
  have c := (b.wait (c := climbed 1012 1010 1080000) (by decide) rfl).then step_second (by decide +kernel)
  have d := (c.wait (c := climbed 1014 1012 1144800) (by decide) rfl).then step_third (by decide +kernel)
  exact (d.wait (c := climbed 1016 1014 1213488) (by decide) rfl).then step_fourth (by decide +kernel)

theorem went_lent : Went bankruptcyBacked lent := by
  have f := (went_halfway.wait (c := climbed 1018 1016 1286297) (by decide) rfl).then step_fifth (by decide +kernel)
  have g := (f.wait (c := climbed 1020 1018 1363474) (by decide) rfl).then step_sixth (by decide +kernel)
  have h := (g.wait (c := climbed 1022 1020 1445282) (by decide) rfl).then step_seventh (by decide +kernel)
  have i := (h.wait (c := climbed 1024 1022 1531998) (by decide) rfl).then step_eighth (by decide +kernel)
  have j := (i.wait (c := climbed 1026 1024 1623917) (by decide) rfl).then step_top (by decide +kernel)
  exact j.then step_lent (by decide +kernel)

/-- A way of both programs together. -/
def Both (a b : World) : Prop := ∃ es, HistoryPath (AnyStep poolsDep dep) (chain a) es (chain b)

theorem Both.then {a b c : World} {e : TxEntry} {runs : List CoreRun} (way : Both a b)
    (step : Step poolsDep dep (chain b) e runs (chain c)) : Both a c :=
  let ⟨_, path⟩ := way
  ⟨_, path_append path (.entry ⟨_, step⟩ (.nil _))⟩

theorem CoreStep.any {a b : World} (step : CoreStep a b) :
    ∃ runs, Step poolsDep dep (chain a) (.other program) runs (chain b) :=
  let ⟨_, _, _, _, step⟩ := step
  ⟨_, step⟩

/-- From the deposit into the bankruptcy buffer on. The cross-margin buffer pool has its shares already. -/
theorem both_lent : Both crossMarginBacked lent := by
  obtain ⟨es, path⟩ := went_lent.kept
  exact ⟨_, .entry ⟨_, deposit_step .bankruptcyBuffer⟩ (path_mono (fun _ _ _ ⟨runs, step, _⟩ => ⟨runs, step⟩) path)⟩

theorem both_broken : Both crossMarginBacked broken := let ⟨_, step⟩ := step_broken.any
  both_lent.then step
theorem both_cleared : Both crossMarginBacked cleared := let ⟨_, step⟩ := step_cleared.any
  both_broken.then step
theorem slotAfter_accts : (chain slotAfter).accts = (chain cleared).accts := by
  unfold chain WitnessAuto.mkChain
  rw [show allAccounts slotAfter = allAccounts cleared from rfl]

/-- A slot passes before the resolve. -/
theorem both_waited : Both crossMarginBacked slotAfter :=
  let ⟨_, path⟩ := both_cleared
  ⟨_, path_append path (.time (c' := chain slotAfter) (by decide +kernel) slotAfter_accts (.nil _))⟩
theorem both_ended : Both crossMarginBacked ended := let ⟨_, step⟩ := step_ended.any
  both_waited.then step

/-! ### Both pools have shares all the way -/

theorem pools_then {a b : World} (way : PoolsWay cleoPaid a) (step : CoreStep a b) : PoolsWay cleoPaid b :=
  let ⟨_, _, _, forUs, _⟩ := step
  way.then forUs

theorem pools_lent : PoolsWay cleoPaid lent := by
  obtain ⟨_, first⟩ := pools_bankruptcyBacked
  obtain ⟨_, rest⟩ := went_lent.ours
  exact ⟨_, path_append first rest⟩
theorem pools_broken : PoolsWay cleoPaid broken := pools_then pools_lent step_broken
theorem pools_cleared : PoolsWay cleoPaid cleared := pools_then pools_broken step_cleared
theorem pools_waited : PoolsWay cleoPaid slotAfter :=
  let ⟨_, path⟩ := pools_cleared
  ⟨_, path_append path (.time (c' := chain slotAfter) (by decide +kernel) slotAfter_accts (.nil _))⟩
theorem pools_ended : PoolsWay cleoPaid ended := pools_then pools_waited step_ended

theorem pooled_lent (kind : PoolKind) : Pooled poolsDep dep (chain lent) (poolKey kind) :=
  pooled pools_lent goes_lent.reached kind (by
    cases kind
    all_goals decide +kernel)
theorem pooled_cleared (kind : PoolKind) : Pooled poolsDep dep (chain cleared) (poolKey kind) :=
  pooled pools_cleared goes_cleared.reached kind (by
    cases kind
    all_goals decide +kernel)
theorem pooled_waited (kind : PoolKind) : Pooled poolsDep dep (chain slotAfter) (poolKey kind) :=
  pooled pools_waited (goes_cleared.wait (c := slotAfter) (by decide) rfl).reached kind (by
    cases kind
    all_goals decide +kernel)
theorem pooled_ended (kind : PoolKind) : Pooled poolsDep dep (chain ended) (poolKey kind) :=
  pooled pools_ended goes_ended.reached kind (by
    cases kind
    all_goals decide +kernel)

/-! ### Sentence by sentence -/

/-- 1: over the loan and the loss, up to the wind-down. Money is still lent. -/
theorem shown1 : Pooled poolsDep dep (chain crossMarginBacked) crossMarginBufferKey ∧
    (poolAt (chain crossMarginBacked) crossMarginBufferKey).poolKind = 0 ∧
    Both crossMarginBacked cleared ∧ Paired dep (chain cleared) crossMarginBufferKey ∧
    (marketOf (chain cleared) crossMarginBufferKey).status ≠ STATUS_RESOLVED ∧
    (marketOf (chain crossMarginBacked) crossMarginBufferKey).crossMarginLent < (marketOf (chain cleared)
        crossMarginBufferKey).crossMarginLent :=
  ⟨pooled_crossMarginBacked, by decide +kernel, both_cleared, show PairedWith dep _ _ _ by decide +kernel,
      by decide +kernel,
    by decide +kernel⟩

/-- 2: the resolve, with 4.822 still lent. The value falls by just that. -/
theorem shown2 : Pooled poolsDep dep (chain slotAfter) crossMarginBufferKey ∧
    (poolAt (chain slotAfter) crossMarginBufferKey).poolKind = 0 ∧
    (∃ runs, Step poolsDep dep (chain slotAfter) (.other program) runs (chain ended)) ∧
    Paired dep (chain slotAfter) crossMarginBufferKey ∧
        (marketOf (chain slotAfter) crossMarginBufferKey).status ≠ STATUS_RESOLVED ∧
    (marketOf (chain ended) crossMarginBufferKey).status = STATUS_RESOLVED ∧
    behind dep (chain slotAfter) crossMarginBufferKey = behind dep (chain ended) crossMarginBufferKey + 4822000 := by
  have a : PairedWith dep (poolAt (chain slotAfter) crossMarginBufferKey) crossMarginBufferKey (chain slotAfter) :=
      by decide +kernel
  have b : PairedWith dep (poolAt (chain ended) crossMarginBufferKey) crossMarginBufferKey (chain ended) :=
      by decide +kernel
  refine ⟨pooled_waited .crossMarginBuffer, by decide +kernel, step_ended.any, a, by decide +kernel, by decide +kernel,
      ?_⟩
  unfold behind
  rw [backing_crossMarginBuffer a (by decide +kernel), backing_crossMarginBuffer b (by decide +kernel)]
  decide +kernel

/-- 3: after it, with a step of a third program. -/
theorem shown3 : Pooled poolsDep dep (chain ended) crossMarginBufferKey ∧
    (poolAt (chain ended) crossMarginBufferKey).poolKind = 0 ∧
    HistoryPath (AnyStep poolsDep dep) (chain ended) [.other systemProgId] (chain tipped) ∧
    (marketOf (chain ended) crossMarginBufferKey).status = STATUS_RESOLVED :=
  ⟨pooled_ended .crossMarginBuffer, by decide +kernel, .entry ⟨_, third_step⟩ (.nil _), by decide +kernel⟩

/-- 4: the bankruptcy buffer pays 100 for a loss that is larger, so it is empty. -/
theorem shown4 : Pooled poolsDep dep (chain lent) bankruptcyBufferKey ∧
    (poolAt (chain lent) bankruptcyBufferKey).poolKind ≠ 0 ∧
    (∃ runs, Step poolsDep dep (chain lent) (.other program) runs (chain broken)) ∧
    behind dep (chain lent) bankruptcyBufferKey = 100000000 ∧ behind dep (chain broken) bankruptcyBufferKey = 0 := by
  have a : PairedWith dep (poolAt (chain lent) bankruptcyBufferKey) bankruptcyBufferKey (chain lent) :=
      by decide +kernel
  have b : PairedWith dep (poolAt (chain broken) bankruptcyBufferKey) bankruptcyBufferKey (chain broken) :=
      by decide +kernel
  refine ⟨pooled_lent .bankruptcyBuffer, by decide +kernel, step_broken.any, ?_, ?_⟩
  · unfold behind
    rw [backing_bankruptcyBuffer a (by decide +kernel)]
    decide +kernel
  · unfold behind
    rw [backing_bankruptcyBuffer b (by decide +kernel)]
    decide +kernel

/-- 5: over ten prices, a trade and a loan the bankruptcy buffer pays nothing. -/
theorem shown5 : Pooled poolsDep dep (chain bankruptcyBacked) bankruptcyBufferKey ∧
    (poolAt (chain bankruptcyBacked) bankruptcyBufferKey).poolKind ≠ 0 ∧
    ∃ es, HistoryPath (fun a e b => ∃ runs, Step poolsDep dep a e runs b ∧ ∀ r ∈ runs, bankruptcyBufferKey ∉ r.signers →
      backing dep (poolAt a bankruptcyBufferKey) bankruptcyBufferKey r.before ≤ backing dep (poolAt a
          bankruptcyBufferKey) bankruptcyBufferKey r.after)
      (chain bankruptcyBacked) es (chain lent) :=
  ⟨pooled_bankruptcyBacked .bankruptcyBuffer, by decide +kernel, went_lent.kept⟩

/-- 6: a step of each program from a state with a pool, and both pools are still the keys of their market at the end. -/
theorem shown6 : Pooled poolsDep dep (chain crossMarginBacked) crossMarginBufferKey ∧
    Paired dep (chain crossMarginBacked) crossMarginBufferKey ∧
    (∃ metas sg data calls runs, runs ≠ [] ∧
      Step poolsDep dep (chain crossMarginBacked) (.ours metas sg data calls) runs (chain bankruptcyBacked)) ∧
    (∃ runs, Step poolsDep dep (chain slotAfter) (.other program) runs (chain ended)) ∧
    Step poolsDep dep (chain ended) (.other systemProgId) [] (chain tipped) ∧ Both crossMarginBacked ended ∧
    ∀ kind, Paired dep (chain ended) (poolKey kind) := by
  refine ⟨pooled_crossMarginBacked, show PairedWith dep _ _ _ by decide +kernel, ⟨_, _, _, _, _, List.cons_ne_nil _ _,
    deposit_step .bankruptcyBuffer⟩, step_ended.any, third_step, both_ended, fun kind => ?_⟩
  change PairedWith dep _ _ _
  cases kind
  all_goals decide +kernel

/-- 7: over the loan. The cash behind the shares falls. -/
theorem shown7 : Pooled poolsDep dep (chain crossMarginBacked) crossMarginBufferKey ∧
    (poolAt (chain crossMarginBacked) crossMarginBufferKey).poolKind = 0 ∧
    Both crossMarginBacked lent ∧ Paired dep (chain crossMarginBacked) crossMarginBufferKey ∧
        Paired dep (chain lent) crossMarginBufferKey ∧
    (marketOf (chain lent) crossMarginBufferKey).crossMarginBuffer.toNat * shares (chain crossMarginBacked)
        crossMarginBufferKey <
      (marketOf (chain crossMarginBacked) crossMarginBufferKey).crossMarginBuffer.toNat * shares (chain lent)
          crossMarginBufferKey ∧
    (marketOf (chain crossMarginBacked) crossMarginBufferKey).maxFrontBps < 10000 :=
  ⟨pooled_crossMarginBacked, by decide +kernel, both_lent, show PairedWith dep _ _ _ by decide +kernel,
    show PairedWith dep _ _ _ by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ### Each sentence is used once

This compiles only while the places above satisfy every premise of the sentence, as the page has it now. -/

/-- 1 -/
example : NoLess dep (chain crossMarginBacked) (chain cleared) crossMarginBufferKey :=
  let ⟨pool, kind, ⟨_, path⟩, paired, status, _⟩ := shown1
  ShareCrossMarginBuffer.crossMarginBufferNeverFalls _ _ _ _ _ _ pool kind path paired status

/-- 2 -/
example : shares (chain ended) crossMarginBufferKey ≤ shares (chain slotAfter) crossMarginBufferKey :=
  let ⟨pool, kind, ⟨_, step⟩, paired, before, after, _⟩ := shown2
  (ShareLoan.resolvingLosesTheLoan _ _ _ _ _ _ _ pool kind step paired before after).1

/-- 3 -/
example : NoLess dep (chain ended) (chain tipped) crossMarginBufferKey :=
  let ⟨pool, kind, path, status⟩ := shown3
  ShareCrossMarginBuffer.resolvedNeverFalls _ _ _ _ _ _ pool kind path status

/-- 4: here the value does fall, so the second case is the one that holds. -/
example : ∃ runs, Step poolsDep dep (chain lent) (.other program) runs (chain broken) ∧
    100000000 ≤ (runs.map (lostBeyond dep (poolAt (chain lent) bankruptcyBufferKey))).sum := by
  obtain ⟨pool, kind, ⟨runs, step⟩, before, after⟩ := shown4
  refine ⟨runs, step, ?_⟩
  have some_ : 0 < shares (chain broken) bankruptcyBufferKey := by decide +kernel
  rcases ShareBankruptcyBuffer.bankruptcyBufferFallsOnlyByLosses _ _ _ _ _ _ _ pool kind step with ⟨-, no⟩ | ⟨-, paid⟩
  · rw [before, after, Nat.zero_mul] at no
    exact absurd no (Nat.not_le_of_lt (Nat.mul_pos (by decide) some_))
  · rwa [before, after, Nat.zero_add] at paid

/-- 5 -/
example : NoLess dep (chain bankruptcyBacked) (chain lent) bankruptcyBufferKey :=
  let ⟨pool, kind, _, path⟩ := shown5
  ShareBankruptcyBuffer.bankruptcyBufferNeverFallsOtherwise _ _ _ _ _ _ pool kind path

/-- 6 -/
example : ∃ runs : List CoreRun, Paired dep (chain bankruptcyBacked) crossMarginBufferKey ∨ ∃ r ∈ runs,
    PairedWith dep (poolAt (chain crossMarginBacked) crossMarginBufferKey) crossMarginBufferKey r.before ∧
    backing dep (poolAt (chain crossMarginBacked) crossMarginBufferKey) crossMarginBufferKey r.before = 0 ∧
    (r.after.acctOrEmpty (poolAt (chain crossMarginBacked) crossMarginBufferKey).market).data.size = 0 :=
  let ⟨pool, paired, ⟨_, _, _, _, runs, _, step⟩, _⟩ := shown6
  ⟨runs, ShareLoan.theKeyStays _ _ _ _ _ _ runs pool step paired⟩

/-- 7: the cash does fall, so the second case is the one that holds. -/
example : let m := marketOf (chain crossMarginBacked) crossMarginBufferKey
    crossMarginTotal m * (10000 - m.maxFrontBps.toNat) * shares (chain lent) crossMarginBufferKey ≤
      (marketOf (chain lent) crossMarginBufferKey).crossMarginBuffer.toNat * 10000 * shares (chain crossMarginBacked)
          crossMarginBufferKey :=
  let ⟨pool, kind, ⟨_, path⟩, before, after, falls, _⟩ := shown7
  (ShareFloor.cashStaysAboveTheLimit _ _ _ _ _ _ pool kind path before after).resolve_left (Nat.not_le_of_lt falls)

end Percolator.BufferPools.Proofs.ShareStory

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.BufferPools.Proofs.ShareStory."
