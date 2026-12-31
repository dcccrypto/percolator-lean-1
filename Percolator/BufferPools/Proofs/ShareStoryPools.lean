import LeanSVM.Verify.TransactionStepWhere
import Percolator.Core.Proofs.StoryPath
import Percolator.BufferPools.Proofs.InitPoolPromises

/-!
# One history of both programs: the two pools are made

The history of Core in `Core/Proofs/Story*.lean`, as the BufferPools program sees it. The market's keys for the
cross-margin buffer and the bankruptcy buffer are the addresses of two pools, computed here. Nobody owned anything of
the BufferPools program before.
-/
set_option autoImplicit false

namespace Percolator.BufferPools.Proofs.ShareStory
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.BufferPools.Audit
open Percolator.BufferPoolsModule (PoolKind)
open Percolator.BufferPoolsModule.Rec (Pool Receipt)
open Percolator.Core.Proofs.Story

/-- Anybody may sign, except for the two pools. -/
def poolsDep : Deployment :=
  .anyone crossMarginFunder BufferPoolsModule.dispatch ConcreteIsOffCurvePda fun k => k = crossMarginBufferKey ∨
      k = bankruptcyBufferKey

/-- The address of the pool of this kind. -/
def poolKey : PoolKind → Pubkey
  | .crossMarginBuffer => crossMarginBufferKey
  | .bankruptcyBuffer => bankruptcyBufferKey

theorem onlyItSigns (kind : PoolKind) : OnlyItSigns poolsDep (poolKey kind) := by
  have off : ConcreteIsOffCurvePda (poolKey kind) := by
    unfold ConcreteIsOffCurvePda
    cases kind
    all_goals decide +kernel
  cases kind
  · exact ⟨off, .inl rfl, fun no => no (.inl rfl), by decide, by decide⟩
  · exact ⟨off, .inr rfl, fun no => no (.inr rfl), by decide, by decide⟩

/-- One successful call as a step of the history, also where Core is the real one. -/
theorem ours_step {op : UInt8} {n : Nat} {w w' : World} {good : VerifyCpiHandler → List (List UInt8) → Prop}
    (d : Attempt BufferPoolsModule.dispatch op n) (from_ : d.c = chain w) (mine : d.pid = crossMarginFunder)
    (signers : ∀ k ∈ d.sg, ed25519IsOffCurve k = false) (ok : d.ok) (to : d.committed = chain w')
    (is : good d.cpi d.linked) : EntryStepWhere poolsDep good (chain w) (.ours d.metas d.sg d.ix d.calls) (chain w') :=
        by
  obtain ⟨post, run, accepted⟩ := ok
  have committed : d.committed = commitIx d.c d.metas d.sg post := by
    unfold Attempt.committed
    rw [Attempt.result_of_run _ run accepted]
  have calls : post.cpiCalls = d.calls := by
    unfold Attempt.calls
    rw [Attempt.result_of_run _ run accepted]
  refine ⟨d.cpi, d.linked, d.returns, post, is, ?_, fun k signs => .inl ⟨trivial, ?_⟩, from_ ▸ d.fits, d.unlinked, ?_,
    calls, ?_, by rw [show poolsDep.progId = d.pid from mine.symm, ← from_]; exact accepted⟩
  · change CpiPolicyNested crossMarginFunder d.cpi
    rw [← mine]
    exact d.policy
  · intro off
    have on := signers k signs
    change ed25519IsOffCurve k = true at off
    rw [on] at off
    cases off
  · change BufferPoolsModule.dispatch ACC_MEM_LO { serializeTxWithCpi (chain w) d.metas d.sg d.ix crossMarginFunder
      d.cpi with
      linkedCalleeProgs := d.linked, cpiReturnDataHandler := d.returns } = _
    rw [← mine, ← from_]
    exact run
  · rw [← to, committed, from_]

/-! ### A record and its bytes -/

theorem same_pool {a b : ByteArray} (sizeA : a.size = Pool.size.toNat) (sizeB : b.size = Pool.size.toNat)
    (marker : byteArrayReadU32 a 0 = byteArrayReadU32 b 0) (same : Pool.readBytes a = Pool.readBytes b) : a = b := by
  refine same_data (sizeA.trans sizeB.symm) ?_
  rw [sizeB]
  simp only [Pool.readBytes, Pool.mk.injEq] at same
  obtain ⟨h1, h2, h3, h4, h5, k1, k2, k3, k4, h6, h7⟩ := same
  exact ((((((((((same32 marker).join (same8 h1)).join (same8 h2)).join (same16 h3)).join (same64 h4)).join
    (same64 h5)).join (sameKey k1)).join (sameKey k2)).join (sameKey k3)).join (sameKey k4)).join (same64 h6)
    |>.join (same64 h7)

theorem pool_is {a : ChainAcct} {b : Body} {pid : Pubkey} (is : IsRecord a pid Pool.size Pool.marker)
    (will : IsBody b Pool.size Pool.marker) (record : Pool.readBytes a.data = Pool.readBytes b.data) :
    a.data = b.data := same_pool is.2.2.1 will.1 (is.2.2.2.trans will.2.symm) record

/-! ### `InitPool` -/

def before : PoolKind → World
  | .crossMarginBuffer => receiptsBlank
  | .bankruptcyBuffer => crossMarginBufferMade
def made : PoolKind → World
  | .crossMarginBuffer => crossMarginBufferMade
  | .bankruptcyBuffer => bankruptcyBufferMade
def poolIn (w : World) : PoolKind → Body
  | .crossMarginBuffer => w.crossMarginBufferPool
  | .bankruptcyBuffer => w.bankruptcyBufferPool

theorem pool_in (w : World) (kind : PoolKind) : (poolIn w kind).at_ (poolKey kind) ∈ allAccounts w := by
  cases kind
  · change w.crossMarginBufferPool.at_ crossMarginBufferKey ∈ _
    stands
  · change w.bankruptcyBufferPool.at_ bankruptcyBufferKey ∈ _
    stands

theorem small_before (kind : PoolKind) : Small (before kind) := by
  cases kind
  all_goals exact small_of (by decide +kernel)

def makeMetas (kind : PoolKind) : List TxAccMeta :=
  [⟨poolKey kind, true⟩, ⟨payer, true⟩, ⟨market, false⟩, ⟨dex, false⟩, ⟨mint, false⟩, ⟨program, false⟩,
    ⟨systemProgId, false⟩]
def makeData (kind : PoolKind) : ByteArray := ⟨⟨kind.initOp :: (u64ToLeBytes 0 ++ u64ToLeBytes 0)⟩⟩

theorem make_once (kind : PoolKind) : ((makeMetas kind).map TxAccMeta.key).Nodup := by
  cases kind
  all_goals decide +kernel

theorem make_short (kind : PoolKind) : (makeData kind).size = 17 := by
  cases kind
  all_goals decide +kernel

/-- `payer` makes the pool of this kind, without waiting times. -/
def make (kind : PoolKind) : InitPoolCall kind where
  c := chain (before kind)
  pid := crossMarginFunder
  sg := [payer]
  ix := makeData kind
  metas := makeMetas kind
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 7
  fits := TxBuilderAuto.agaveTxBounds_of_slot_sizes (show 7 ≤ _ by decide) (by
    rw [make_short]
    decide) fun m _ => Nat.le_trans (size_le (small_before kind) m.key) (by decide)
  opcode := by
    cases kind
    all_goals decide +kernel
  policy := defaultCpiHandler_satisfies_cpiPolicyNested crossMarginFunder
  unlinked := unlinked_nil

theorem crossMarginBuffer_seeds : (make .crossMarginBuffer).seeds =
    u32ToLeBytes 0x70736E69 ++ pubkeyToBytes market ++ u64ToLeBytes 0 ++ u64ToLeBytes 0 := by decide +kernel
theorem bankruptcyBuffer_seeds : (make .bankruptcyBuffer).seeds =
    u32ToLeBytes 0x70667562 ++ pubkeyToBytes market ++ u64ToLeBytes 0 ++ u64ToLeBytes 0 := by decide +kernel

/-- The bump of the address. -/
def bumpOf : PoolKind → UInt8
  | .crossMarginBuffer => 254
  | .bankruptcyBuffer => 253

theorem address (kind : PoolKind) : CanonicalBump (make kind).seeds crossMarginFunder (poolKey kind) (bumpOf kind) := by
  cases kind
  · rw [crossMarginBuffer_seeds]
    unfold CanonicalBump
    decide +kernel
  · rw [bankruptcyBuffer_seeds]
    unfold CanonicalBump
    decide +kernel

theorem make_ok (kind : PoolKind) : (make kind).ok := by
  have onChain : (make kind).OnChain := by
    unfold InitPoolCall.OnChain UsualRent
    cases kind
    all_goals decide +kernel
  refine (InitPoolPromises.promises.1.2 _ (make kind)).2 onChain ?_
  have there := address kind
  revert there onChain
  cases kind
  all_goals
    intro _ there
    unfold InitPoolCall.Allowed CanPay
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨_, there⟩, ?_, ?_, ⟨?_, ?_, fun _ => ⟨⟨?_, ?_⟩, ?_⟩⟩, ?_⟩
    all_goals decided

/-- What the pool and who pays hold afterwards. -/
def makes (kind : PoolKind) : List ChainAcct :=
  [(poolIn (made kind) kind).at_ (poolKey kind), (made kind).payer.at_ payer]

theorem make_kept (kind : PoolKind) :
    (∀ a ∈ allAccounts (made kind), a ∈ allAccounts (before kind) ∨ a ∈ makes kind) ∧
    ∀ a ∈ makes kind, a ∈ allAccounts (made kind) := by
  have both : ∀ a ∈ makes kind, a ∈ allAccounts (made kind) := by
    simp only [makes, List.forall_mem_cons]
    exact ⟨pool_in _ kind, payer_in, fun _ no => absurd no List.not_mem_nil⟩
  cases kind
  · exact ⟨(turn_crossMarginBuffer_paid receiptsBlank _ _).1, both⟩
  · exact ⟨(turn_bankruptcyBuffer_paid crossMarginBufferMade _ _).1, both⟩

theorem accounts_eq {a b : ChainAcct} (key : a.key = b.key) (owner : a.owner = b.owner)
    (lamports : a.lamports = b.lamports) (data : a.data = b.data) (executable : a.executable = b.executable) :
    a = b := by
  cases a
  cases b
  simp_all

/-- The record that the pool becomes. -/
theorem made_record (kind : PoolKind) : IsBody (poolIn (made kind) kind) Pool.size Pool.marker ∧
    Pool.readBytes (poolIn (made kind) kind).data = { Pool.readBytes ByteArray.empty with
      bump := bumpOf kind, poolKind := match kind with | .crossMarginBuffer => 0 | .bankruptcyBuffer => 1
      cooldownSlots := (make kind).cooldown, totalShares := 0, percolatorProg := program, dex := dex
      market := market, quoteMint := mint, withdrawDelaySlots := (make kind).delay
      marketId := (make kind).mkt.before.marketId } := by
  unfold IsBody
  cases kind
  all_goals decide +kernel

theorem pool_made (kind : PoolKind) :
    (make kind).committed.acctOrEmpty (poolKey kind) = (poolIn (made kind) kind).at_ (poolKey kind) := by
  have ok := make_ok kind
  obtain ⟨-, is, bump, canonical, record⟩ := InitPoolPromises.promises.2.1 _ (make kind) ok
  obtain ⟨-, new, -⟩ := InitPoolPromises.promises.2.2.1 _ (make kind) ok
  obtain ⟨will, wanted⟩ := made_record kind
  have there : (make kind).pool.new = (make kind).pool.committed := (make kind).after_survivor ok is.1
  obtain rfl : bump = bumpOf kind :=
    congrArg Prod.snd (Option.some.inj (Eq.trans (Eq.symm canonical) (address kind)))
  have data := pool_is is will (record.trans (Eq.trans (by
    cases kind
    all_goals rfl) wanted.symm))
  rw [there] at data
  have same := Core.Proofs.Committed.shell (make kind) (poolKey kind)
  have lamports : ((make kind).committed.acctOrEmpty (poolKey kind)).lamports = poolRent := by
    refine UInt64.toNat_inj.mp (new.2.2.2.trans ?_)
    unfold missing
    cases kind
    all_goals decide +kernel
  refine accounts_eq (same.1.trans ?_) (new.2.1.trans ?_) (lamports.trans ?_) data (same.2.trans ?_)
  all_goals
    cases kind
    all_goals decide +kernel

theorem payer_paid (kind : PoolKind) : (make kind).committed.acctOrEmpty payer = (made kind).payer.at_ payer := by
  obtain ⟨-, -, less, only⟩ := InitPoolPromises.promises.2.2.1 _ (make kind) (make_ok kind)
  have lamports : ((make kind).committed.acctOrEmpty payer).lamports = (made kind).payer.lamports := by
    have amount : ((made kind).payer.lamports).toNat + missing (make kind).c.rent (make kind).pool Pool.size =
        (make kind).payer.old.lamports.toNat := by
      unfold missing
      cases kind
      all_goals decide +kernel
    change ((make kind).committed.acctOrEmpty payer).lamports.toNat + _ = _ at less
    exact UInt64.toNat_inj.mp (by omega)
  change (make kind).committed.acctOrEmpty payer = { (make kind).payer.old with
    lamports := ((make kind).committed.acctOrEmpty payer).lamports } at only
  have old : (make kind).payer.old = (before kind).payer.at_ payer := holds payer_in
  rw [only, lamports, old]
  cases kind
  all_goals rfl

/-- Anybody makes the pool that the market names. -/
theorem to_made (kind : PoolKind) (good : VerifyCpiHandler → List (List UInt8) → Prop)
    (is : good defaultCpiHandler []) :
    EntryStepWhere poolsDep good (chain (before kind))
      (.ours (make kind).metas (make kind).sg (make kind).ix (make kind).calls)
      (chain (made kind)) := by
  have kept := make_kept kind
  refine ours_step (make kind) rfl rfl (show ∀ k ∈ [payer], ed25519IsOffCurve k = false by decide +kernel)
    (make_ok kind)
    (committed_changes (make kind) rfl (make_ok kind) (makes kind) ?_ ?_ ?_ kept.1 fun a member =>
      ⟨kept.2 a member, ?_⟩) is
  · intro k other
    refine (InitPoolPromises.promises.2.2.1 _ (make kind) (make_ok kind)).1 k fun member => other ?_
    simp only [makes, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at member ⊢
    exact member.symm
  · cases kind
    all_goals rfl
  · cases kind
    all_goals decide +kernel
  · simp only [makes, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact pool_made kind
    · exact payer_paid kind

end Percolator.BufferPools.Proofs.ShareStory

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.BufferPools.Proofs.ShareStory."
