import LeanSVM.Verify.HandlerMeetsCreate
import LeanSVM.Verify.Hygiene
import Percolator.BufferPools.Audit.BufferPoolsInitPool
import Percolator.BufferPools.Abi.BufferPools
import Percolator.BufferPools.Proofs.Records

/-! The promises of `InitPool`, for both kinds of pool. -/
set_option autoImplicit false

namespace Percolator.BufferPools.Proofs.InitPoolPromises

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Svm.WitnessKit
open Percolator Percolator.BufferPoolsModule Percolator.BufferPoolsModule.Rec Percolator.BufferPools.Audit

variable {kind : PoolKind}

/-! ### The handler behind the two opcodes -/

abbrev entry (kind : PoolKind) : Ptr → SolanaM Unit :=
  CheckedDispatch.exactly InitPool.count (Handler.createEntry (newPool kind) (initPool kind) PErr.aliasedAccounts)
    Err.invalidArgument

theorem crossMarginBufferIs : initCrossMarginBufferEntry = entry .crossMarginBuffer :=
  funext fun input => congrFun (congrArg (fun e => CheckedDispatch.exactly 7 e Err.invalidArgument)
    (funext fun _ => DslEvent.verifiedBody_eq ..)) input

theorem bankruptcyBufferIs : initBankruptcyBufferEntry = entry .bankruptcyBuffer :=
  funext fun input => congrFun (congrArg (fun e => CheckedDispatch.exactly 7 e Err.invalidArgument)
    (funext fun _ => DslEvent.verifiedBody_eq ..)) input

theorem routes : ∀ kind : PoolKind, Attempt.Routes BufferPoolsModule.dispatch kind.initOp (entry kind)
  | .crossMarginBuffer => crossMarginBufferIs ▸ Attempt.Routes.of_rows dispatch_rows
      (show ((0 : UInt8), initCrossMarginBufferEntry) ∈ rows from .head _) (by decide)
  | .bankruptcyBuffer => bankruptcyBufferIs ▸ Attempt.Routes.of_rows dispatch_rows
      (show ((7 : UInt8), initBankruptcyBufferEntry) ∈ rows from
        .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (by decide)

theorem safe (kind : PoolKind) (now : UInt64) : (initPool kind now).toUpdateN.Safe :=
  (initPool kind now).safe (tSpecs := nofun) (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0) (fun _ _ _ _ _ _ _ _ _ i => i.elim0)

theorem bounded (kind : PoolKind) (now : UInt64) : (initPool kind now).toUpdateN.Bounded := by
  refine (initPool kind now).bounded (fun p hp => ?_) (fun x long sat _ => ?_)
  · simp only [initPool, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨trivial, trivial⟩
    · exact ⟨trivial, trivial⟩
    · exact ⟨trivial, show 0 + 4 ≤ Percolator.Rec.Market.size.toNat by decide⟩
    · exact ⟨trivial, show 0 + 4 ≤ 80 by decide⟩
    · exact ⟨trivial, trivial⟩
  · have mktSize : UInt64.ofNat (x.acct InitPool.mkt).data.size = Percolator.Rec.Market.size :=
      (sat _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))).exactSize _ rfl
    have dexSize : UInt64.ofNat (x.acct InitPool.dex).data.size = Percolator.Rec.Dex.size :=
      (sat _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))).exactSize _ rfl
    have mintSize : UInt64.ofNat (x.acct InitPool.mint).data.size = 82 :=
      (sat _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))).exactSize _ rfl
    change 17 ≤ x.ix.size at long
    simp only [initPool]
    repeat' first
      | exact trivial
      | apply And.intro
      | intro _ _
    all_goals first
      | (show (_ : Nat) ≤ (UInt64.ofNat (x.acct InitPool.mkt).data.size).toNat
         rw [mktSize]
         cases kind
         all_goals decide)
      | (show (_ : Nat) ≤ (UInt64.ofNat (x.acct InitPool.mint).data.size).toNat
         rw [mintSize]
         decide)
      | (show (_ : Nat) ≤ (UInt64.ofNat (x.acct InitPool.dex).data.size).toNat
         rw [dexSize]
         decide)
      | exact Nat.le_trans (show _ ≤ 17 by decide) long

/-! ### What the handler checks -/

/-- What the handler reads of an allowed call. -/
def seen (d : InitPoolCall kind) : InitView :=
  ⟨UInt64.ofNat d.ix.size, d.cooldown, d.delay, d.mkt.before.marketId, d.core.key, d.dex.key, d.mkt.key, d.mint.key⟩

theorem seeds_of (d : InitPoolCall kind) : (newPool kind).address.flatBytes d.inputs = d.seeds := by
  cases kind
  all_goals
    unfold InitPoolCall.seeds
    rw [List.append_assoc, List.append_assoc]
    rfl

/-- A spec of a Core record of exact size is `IsRecord` with Core's key. -/
theorem core_record_iff (x : Query.Inputs (Fin InitPool.count)) (i : Fin InitPool.count) (size : UInt64) (mark : UInt32)
    (err : UInt64) (small : (x.acct i).data.size < 2 ^ 64) :
    ({ owner := .account InitPool.core, minSize := size, exactSize := some size, tag := some (0, mark),
       errTag := err } : AccountSpec (Fin InitPool.count)).Sat x i ↔
    (x.acct i).lamports ≠ 0 ∧ (x.acct i).owner = x.key InitPool.core ∧ (x.acct i).data.size = size.toNat ∧
      byteArrayReadU32 (x.acct i).data 0 = mark := by
  have exact_ : UInt64.ofNat (x.acct i).data.size = size ↔ (x.acct i).data.size = size.toNat := by
    rw [← UInt64.toNat_inj, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
  constructor
  · intro sat
    exact ⟨sat.lamports rfl, sat.owner, exact_.mp (sat.exactSize _ rfl), sat.tag 0 _ rfl⟩
  · rintro ⟨lamports, owner, length, tag⟩
    exact { writable := nofun, signer := nofun, owner := owner, minSize := fun _ => by
              rw [exact_.mpr length]
              exact UInt64.le_refl _
            magic := nofun
            tag := fun off expected same => by
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj same)
              exact tag
            lamports := fun _ => lamports
            exactSize := fun n same => by
              obtain rfl := Option.some.inj same
              exact exact_.mpr length }

theorem specs_iff (d : InitPoolCall kind) : (∀ p ∈ (initPool kind d.c.slot).specs, p.2.Sat d.inputs p.1) ↔
    d.pool.writable ∧ (d.payer.writable ∧ d.payer.signed) ∧
    IsRecord d.mkt.old d.core.key Percolator.Rec.Market.size Percolator.Rec.Market.marker ∧
    IsRecord d.dex.old d.core.key Percolator.Rec.Dex.size Percolator.Rec.Dex.marker ∧
    d.mint.old.data.size = 82 := by
  have small (i : Fin InitPool.count) : (d.inputs.acct i).data.size < 2 ^ 64 := by
    have room := d.fits.2.1 _ (List.getElem_mem (Nat.lt_of_lt_of_le i.isLt d.enough))
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) room
  have mkt := core_record_iff d.inputs InitPool.mkt Percolator.Rec.Market.size Percolator.Rec.Market.marker
    PErr.invalidMagic (small _)
  have dex := core_record_iff d.inputs InitPool.dex Percolator.Rec.Dex.size Percolator.Rec.Dex.marker
    PErr.invalidMagic (small _)
  have mint : ({ minSize := 82, exactSize := some 82 } : AccountSpec (Fin InitPool.count)).Sat d.inputs InitPool.mint ↔
      d.mint.old.data.size = 82 := by
    have exact_ : UInt64.ofNat (d.inputs.acct InitPool.mint).data.size = 82 ↔
        (d.inputs.acct InitPool.mint).data.size = 82 := by
      rw [← UInt64.toNat_inj, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (small _)]
      rfl
    constructor
    · intro sat
      exact exact_.mp (sat.exactSize _ rfl)
    · intro length
      exact { writable := nofun, signer := nofun, owner := trivial, minSize := fun _ => by
                rw [exact_.mpr length]
                exact UInt64.le_refl _
              magic := nofun, tag := nofun, lamports := nofun
              exactSize := fun n same => by
                obtain rfl := Option.some.inj same
                exact exact_.mpr length }
  spec_facts [initPool]
  rw [mkt, dex, mint]
  exact Iff.rfl

theorem reads_iff (d : InitPoolCall kind) (v : InitView) : (initPool kind d.c.slot).read.eval d.inputs = .ok v ↔
    d.mkt.before.dex = d.dex.key ∧ d.authority = d.pool.key ∧ d.dex.before.quoteMint = d.mint.key ∧
    d.mint.old.owner = splTokenProgId ∧ d.mint.old.lamports ≠ 0 ∧ byteArrayRead d.mint.old.data 45 = 1 ∧
    d.mint.key ≠ nativeMintPubkey ∧ d.cooldown.toNat ≤ 1_512_000 ∧ d.delay.toNat ≤ 1_512_000 ∧ v = seen d := by
  have wait_ (i : UInt64) (h) : (arg (ι := Fin InitPool.count) (l := 17) i h).eval d.inputs =
      .ok (byteArrayReadU64 d.ix i.toNat) := rfl
  have owner : (keyEqConst (ι := Fin InitPool.count) (l := 17) (Key.owner InitPool.mint) splTokenProgId).eval d.inputs =
      .ok (decide (d.mint.old.owner = splTokenProgId)) := rfl
  have there : (requireLamports (ι := Fin InitPool.count) (l := 17) InitPool.mint PErr.invalidTokenProg).eval
      d.inputs = .ok () ↔ d.mint.old.lamports ≠ 0 := by
    have read : (Query.lamports (ι := Fin InitPool.count) (l := 17) InitPool.mint).eval d.inputs =
        .ok d.mint.old.lamports := rfl
    simp only [requireLamports]
    query_ok [read]
    exact Iff.rfl
  have ready : (Query.byte (ι := Fin InitPool.count) (l := 17) InitPool.mint 45).eval d.inputs =
      .ok (byteArrayRead d.mint.old.data 45) := rfl
  have native : (keyEqConst (ι := Fin InitPool.count) (l := 17) (Key.account InitPool.mint) nativeMintPubkey).eval
      d.inputs = .ok (decide (d.mint.key = nativeMintPubkey)) := rfl
  have number : (Percolator.Rec.Market.q.marketId (l := 17) InitPool.mkt).eval d.inputs =
      .ok d.mkt.before.marketId := rfl
  have limit : ∀ n : UInt64, n ≤ MAX_COOLDOWN_SLOTS ↔ n.toNat ≤ 1_512_000 := fun _ => UInt64.le_iff_toNat_le
  have limit' : ∀ n : UInt64, n ≤ MAX_WITHDRAW_DELAY_SLOTS ↔ n.toNat ≤ 1_512_000 := fun _ => UInt64.le_iff_toNat_le
  cases kind
  all_goals
    simp only [initPool]
    query_ok [Percolator.Rec.Market.q.dex, PoolKind.authOff, readKey, poolTokenProg, wait_, owner,
      number, limit, limit', there, ready, native, Except.ok.injEq, exists_eq_left', Bool.not_eq_true',
      decide_eq_false_iff_not]
    exact ⟨fun ⟨a, b, c, e, l, r, m, f, g, h⟩ => ⟨a, b, c, e, l, r, m, f, g, h.symm⟩,
      fun ⟨a, b, c, e, l, r, m, f, g, h⟩ => ⟨a, b, c, e, l, r, m, f, g, h.symm⟩⟩

theorem computes_iff (d : InitPoolCall kind) (u : Unit) :
    ((initPool kind d.c.slot).compute (seen d) d.c.slot).eval = .ok u ↔ d.ix.size = 17 := by
  rw [← d.ix_size_iff 17 (by decide)]
  simp only [initPool, seen, Scalar.eval_ok_require, beq_iff_eq]
  rfl

theorem meets_iff (d : InitPoolCall kind) :
    d.Meets (initPool kind d.c.slot) ↔
    d.metas.length = 7 ∧ d.Distinct ∧
    (d.pool.writable ∧ (d.payer.writable ∧ d.payer.signed) ∧
      IsRecord d.mkt.old d.core.key Percolator.Rec.Market.size Percolator.Rec.Market.marker ∧
      IsRecord d.dex.old d.core.key Percolator.Rec.Dex.size Percolator.Rec.Dex.marker ∧
      d.mint.old.data.size = 82) ∧
    (d.mkt.before.dex = d.dex.key ∧ d.authority = d.pool.key ∧ d.dex.before.quoteMint = d.mint.key ∧
      d.mint.old.owner = splTokenProgId ∧ d.mint.old.lamports ≠ 0 ∧ byteArrayRead d.mint.old.data 45 = 1 ∧
      d.mint.key ≠ nativeMintPubkey ∧ d.cooldown.toNat ≤ 1_512_000 ∧ d.delay.toNat ≤ 1_512_000) ∧
    d.ix.size = 17 := by
  constructor
  · rintro ⟨count, distinct, sat, v, u, read, computed⟩
    obtain ⟨a, b, c, e, l, r, m, f, g, rfl⟩ := (reads_iff d v).mp read
    exact ⟨count, distinct, (specs_iff d).mp sat, ⟨a, b, c, e, l, r, m, f, g⟩, (computes_iff d u).mp computed⟩
  · rintro ⟨count, distinct, sat, ⟨a, b, c, e, l, r, m, f, g⟩, size⟩
    exact ⟨count, distinct, (specs_iff d).mpr sat, seen d, (), (reads_iff d _).mpr ⟨a, b, c, e, l, r, m, f, g, rfl⟩,
      (computes_iff d ()).mpr size⟩

/-! ### What a success did -/

theorem success (d : InitPoolCall kind) (ok : d.ok) :
    d.Meets (initPool kind d.c.slot) ∧
    d.AccountMade (initPool kind d.c.slot) (newPool kind) (seen d) () := by
  obtain ⟨meets, made⟩ := d.met_create_routed (initPool kind) (create := newPool kind) (routes kind) (safe _ _)
    (bounded _ _) (fun i => i.elim0) ok (show 7 < 2 ^ 64 by decide)
  obtain ⟨_, _, _, read, size⟩ := (meets_iff d).mp meets
  obtain ⟨a, b, c, e, l, r, m, f, g⟩ := read
  exact ⟨meets, made _ _ ((reads_iff d _).mpr ⟨a, b, c, e, l, r, m, f, g, rfl⟩) ((computes_iff d ()).mpr size)⟩

/-- The pool that the call writes. -/
def newRecord (d : InitPoolCall kind) (bump : UInt8) : Pool :=
  Pool.mk bump kind.byte 0 d.cooldown 0 d.core.key d.dex.key d.mkt.key d.mint.key d.delay d.mkt.before.marketId

theorem made (d : InitPoolCall kind) (ok : d.ok) : New d.c.rent d.pid Pool.size d.pool ∧
    Paid d.payer (missing d.c.rent d.pool Pool.size) ∧ d.pool.Survives ∧
    d.pool.new.data = DslLifecycle.applyWordsBytes (DslCreateRecord.zeroData Pool.size)
      (Pool.init (newRecord d ((newPool kind).address.bump d.inputs))).words :=
  d.created ok (success d ok).2.created id Pool.readBytes

/-! ### The promises -/

theorem onlyAndAlways : InitPoolCall.OnlyAndAlwaysIfAllowed := by
  refine ⟨fun kind => Attempt.exactlyOf fun d ok => d.ran_routed (routes kind) ok,
    fun kind d => ⟨fun ok => ?_, fun ⟨usual, plainPayer, plain⟩ allowed => ?_⟩⟩
  · obtain ⟨meets, account⟩ := success d ok
    obtain ⟨count, distinct, ⟨poolW, ⟨payerW, payerS⟩, mkt, dex, sized⟩, ⟨a, b, c, e, l, r, m, f, g⟩, size⟩ :=
      (meets_iff d).mp meets
    have address := (d.address_iff (newPool kind).owned).mp account.address
    rw [seeds_of] at address
    obtain ⟨_, paid, _, _⟩ := made d ok
    have created := account.created
    refine ⟨count, distinct, size, mkt, dex, a, b, c, ⟨l, e, sized, r, m⟩, f, g, address, poolW, created.unused,
      ⟨payerS, payerW, fun need => ?_⟩, account.system⟩
    have less : (d.c.acctOrEmpty (d.key InitPool.pool)).lamports.toNat <
        rentExemptMinBalance d.c.rent Pool.size.toNat := Nat.lt_of_sub_pos need
    refine ⟨⟨created.payerSystem less, created.payerEmpty less⟩, ?_⟩
    have total := paid.1
    exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq total)
  · obtain ⟨count, distinct, size, mkt, dex, a, b, c, ⟨l, e, sized, r, m⟩, f, g, address, poolW, unused, pays,
      system⟩ := allowed
    have long : UInt64.toNat 17 ≤ d.ix.size := by
      rw [size]
      decide
    have len : UInt64.ofNat d.ix.size = 17 := by
      rw [size]
      rfl
    refine d.meets_create_routed (initPool kind) (create := newPool kind) (routes kind) (safe _ _) (bounded _ _)
      (fun p listed => (List.not_mem_nil listed).elim) long
      ((meets_iff d).mpr ⟨count, distinct, ⟨poolW, ⟨pays.2.1, pays.1⟩, mkt, dex, sized⟩,
        ⟨a, b, c, e, l, r, m, f, g⟩, size⟩)
      ?_ (fun i => i.elim0) (show 7 < 2 ^ 64 by decide)
    have different : d.payer.key ≠ d.pool.key := by
      have few : (d.metas.map (·.key)).length = 7 := (List.length_map _).trans count
      intro same
      refine absurd ?_ (List.pairwise_iff_getElem.mp distinct 0 1 (few ▸ by decide) (few ▸ by decide) (by decide))
      simp only [List.getElem_map]
      exact same.symm
    refine d.can_create (readPayer := id) (readRecord := Pool.readBytes) (readSystem := id)
      (by
        rw [seeds_of]
        exact address) ?_ system different unused poolW pays plain plainPayer usual
    simp only [newPool, PdaCheck.bounded, PdaSeeds.fits, PdaSeedItem.fits, Query.Key.fits, true_and]
    change UInt64.toNat 1 + 8 ≤ (UInt64.ofNat d.ix.size).toNat ∧ UInt64.toNat 9 + 8 ≤ (UInt64.ofNat d.ix.size).toNat
    rw [len]
    decide

theorem exactlyThisPool : InitPoolCall.ExactlyThisPool := by
  intro kind d ok
  obtain ⟨new, _, stays, bytes⟩ := made d ok
  have wide : Pool.size.toNat ≤ (DslCreateRecord.zeroData Pool.size).size := by
    rw [DslCreateRecord.zeroData, ByteArray.size, Array.size_replicate]
    exact Nat.le_refl _
  have bump := d.address_bump (newPool kind).owned (success d ok).2.address
  rw [seeds_of] at bump
  refine ⟨rfl, ?_, _, bump, ?_⟩
  · have same : d.pool.new = d.pool.committed := d.after_survivor ok stays
    refine ⟨stays, ?_, ?_, ?_⟩
    · rw [same]
      exact new.2.1
    · rw [same]
      exact new.2.2.1
    · rw [bytes]
      exact Pool.init_marker _ _ (Nat.le_trans (by decide) wide)
  · change Pool.readBytes d.pool.new.data = _
    rw [bytes, Pool.readBytes_init _ _ wide]
    cases kind
    all_goals rfl

theorem payerPays : InitPoolCall.PayerPaysTheRent := by
  intro kind d ok
  obtain ⟨new, paid, _, _⟩ := made d ok
  refine ⟨?_, new, paid⟩
  have writes : WroteBut d.c d.committed d.pid [] [d.key InitPool.payer, d.key InitPool.pool] :=
    (success d ok).2.wrote
  refine d.onlyChanges writes (fun p member => (List.not_mem_nil member).elim) (fun k member => ?_)
  exact member

/-- `InitPool` takes nothing from a payer that holds data, so never from a receipt or a pool. It follows from 1
and 3. -/
theorem takesNothingFromData (kind : PoolKind) (d : InitPoolCall kind) (ok : d.ok) (holds : d.payer.old.data.size ≠ 0) :
    d.payer.committed = d.payer.old := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, pays, _⟩ := (onlyAndAlways.2 kind d).1 ok
  obtain ⟨_, _, paid⟩ := payerPays kind d ok
  have none : missing d.c.rent d.pool Pool.size = 0 :=
    Nat.eq_zero_of_not_pos fun need => holds (pays.2.2 need).1.2
  have total := paid.1
  rw [none] at total
  have same : d.payer.committed.lamports = d.payer.old.lamports := UInt64.toNat_inj.mp total
  rw [paid.2, same]

/-! ### Examples -/

open Percolator.BufferPools.Abi

/-- The address of the bankruptcy buffer pool of the same market and waiting times as `newPoolKey`. -/
abbrev bankruptcyPoolKey : Pubkey :=
  ⟨8275442727359356586, 9866752823345657336, 2377384687143078534, 2179524679242162822⟩

abbrev poolKey : PoolKind → Pubkey
  | .crossMarginBuffer => newPoolKey
  | .bankruptcyBuffer => bankruptcyPoolKey

/-- A market that names both pools. -/
def bothMkt : ChainAcct :=
  let m := mkNewPoolMktAcct
  { m with data := patchBytes m.data Percolator.Rec.Market.bankruptcyBufferAuthOff.toNat (pubkeyToBytes
      bankruptcyPoolKey) }

/-- `funded`: somebody sent 1,000,000 lamports to the address before. -/
def held (funded : Bool) : UInt64 := if funded then 1_000_000 else 0

def world (kind : PoolKind) (funded : Bool) : Chain :=
  mkPoolsChain 10 [mkSysAcct (poolKey kind) (held funded), mkSysAcct poolsPayerKey 5_000_000, bothMkt, mkPoolsDexAcct,
    mkMintAcct,
    mkCoreProgAcct, mkSysProgAcct]

def data (kind : PoolKind) : ByteArray := ⟨⟨[kind.initOp] ++ u64ToLeBytes 0 ++ u64ToLeBytes 100⟩⟩

def metas (kind : PoolKind) : List TxAccMeta :=
  initPoolMetas (poolKey kind) poolsPayerKey poolsMktKey poolsDexKey poolsMintKey poolsCoreProgKey

def example_ (kind : PoolKind) (funded : Bool) : InitPoolCall kind where
  c := world kind funded
  pid := poolsPid
  sg := [poolsPayerKey]
  ix := data kind
  metas := metas kind
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 7
  fits := TxBuilderAuto.agaveTxBounds_of_slot_sizes (show 7 ≤ _ by decide) (by
    cases kind
    all_goals decide) fun m member =>
    Nat.le_trans (by
      revert m
      cases kind
      all_goals cases funded
      all_goals decide +kernel : ((world kind funded).acctOrEmpty m.key).data.size ≤ 10_000) (by decide)
  opcode := by
    cases kind
    all_goals decide +kernel
  policy := defaultCpiHandler_satisfies_cpiPolicyNested poolsPid
  unlinked := unlinked_nil

theorem example_allowed (kind : PoolKind) (funded : Bool) :
    (example_ kind funded).OnChain ∧ (example_ kind funded).Allowed ∧
      (example_ kind funded).pool.old.lamports = held funded := by
  have onChain : (example_ kind funded).OnChain := by
    unfold InitPoolCall.OnChain UsualRent
    cases kind
    all_goals cases funded
    all_goals decide +kernel
  have address : AtCanonical (example_ kind funded).seeds poolsPid (poolKey kind) := by
    cases kind
    · cases funded
      all_goals exact ⟨254, by
        unfold CanonicalBump
        decide +kernel⟩
    · cases funded
      all_goals exact ⟨253, by
        unfold CanonicalBump
        decide +kernel⟩
  refine ⟨onChain, ?_, by
    cases kind
    all_goals cases funded
    all_goals decide +kernel⟩
  unfold InitPoolCall.Allowed Attempt.Distinct IsRecord Core.Audit.InitDex.Money Unused CanPay
  refine ⟨rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_10 => exact address
  case refine_11 =>
    change metaIsWritable (example_ kind funded).metas (example_ kind funded).pool.key = true
    cases kind
    all_goals cases funded
    all_goals decide +kernel
  case refine_13 =>
    refine ⟨?_, ?_, fun _ => ⟨⟨?_, ?_⟩, ?_⟩⟩
    · change (example_ kind funded).payer.key ∈ (example_ kind funded).sg
      cases kind
      all_goals cases funded
      all_goals decide +kernel
    · change metaIsWritable (example_ kind funded).metas (example_ kind funded).payer.key = true
      cases kind
      all_goals cases funded
      all_goals decide +kernel
    all_goals cases kind
    all_goals cases funded
    all_goals decide +kernel
  all_goals cases kind
  all_goals cases funded
  all_goals decide +kernel

theorem someCallSucceeds : InitPoolCall.SomeCallSucceeds := by
  have made (kind : PoolKind) (funded : Bool) :
      (example_ kind funded).OnChain ∧ (example_ kind funded).ok ∧
        (example_ kind funded).pool.old.lamports = held funded := by
    obtain ⟨onChain, allowed, same⟩ := example_allowed kind funded
    exact ⟨onChain, (onlyAndAlways.2 kind _).2 onChain allowed, same⟩
  intro kind
  obtain ⟨chain, ok, none_⟩ := made kind false
  obtain ⟨chain', ok', some_⟩ := made kind true
  refine ⟨⟨_, chain, ok, none_⟩, ⟨_, chain', ok', ?_⟩⟩
  rw [some_]
  decide

theorem promises : InitPoolCall.Promises :=
  ⟨onlyAndAlways, exactlyThisPool, payerPays, someCallSucceeds⟩

end Percolator.BufferPools.Proofs.InitPoolPromises

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.BufferPools.Proofs.InitPoolPromises."
