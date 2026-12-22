import LeanSVM.Verify.StrictInput
import LeanSVM.Verify.HandlerGuard
import LeanSVM.Verify.MathSpecs
import Percolator.Verify.PromiseDelayedExitFwdKit
import Percolator.Insurance.Proofs.CancelRun
import Percolator.Insurance.Proofs.RequestRun

/-! Insurance and buffer receipt contracts over the account database. -/
namespace Percolator.Verify.PromiseInsBufDelayedExitFwd
open LeanSVM LeanSVM.Verify HandlerContract Percolator.InsuranceModule

/-- Typed view of the `InsReceipt` account (`InsRecOff`). -/
svm_struct InsReceipt where
  | magic : u32 @ 0
  | shares : u64 @ 8
  | pool : pubkey @ 16
  | owner : pubkey @ 48
  | depositSlot : u64 @ 80
  | pending : u64 @ 88
  | unlock : u64 @ 96
  | startSlot : u64 @ 104
  | requestSlot : u64 @ 112
  | exitCap : u64 @ 120
  | minShares : u64 @ 128

abbrev recOf (c : Chain) (k : Pubkey) : InsReceipt := InsReceipt.readBytes (c.acctOrEmpty k).data

/-- Transaction privileges are independent of the instruction. The owner may be the fee payer. -/
structure QueueShape where
  receipt : Bool := true
  owner : Bool := false
  extra : List TxAccMeta := []
  pool : Bool := false
  market : Bool := false

def cancelMetas (receipt owner : Pubkey) (q : QueueShape := {}) : List TxAccMeta :=
  ⟨receipt, q.receipt⟩ :: ⟨owner, q.owner⟩ :: q.extra

def queueFields (pending slot unlock cap : UInt64) : Contract.Words :=
  [(InsRecOff.pendingWithdrawShares, pending), (InsRecOff.withdrawRequestSlot, slot),
   (InsRecOff.withdrawUnlockSlot, unlock), (InsRecOff.exitCapPayout, cap)]

/-! ### An entry that refuses more accounts than it names -/

/-- The contract `K` of a handler with `n` accounts, for the entry that refuses any other number. -/
abbrev exact (n : Nat) (ms : List TxAccMeta) (K : Contract) : Contract := .seq (.require (ms.length == n)) K

theorem exact_enabled {n : Nat} {ms : List TxAccMeta} {K : Contract} {pda : Pubkey → Pubkey → Prop} {s : Scope}
    {db : AccountDb} : (exact n ms K).Enabled pda s db ↔ ms.length = n ∧ K.Enabled pda s db :=
  and_congr_left' beq_iff_eq

theorem exact_verified {n : Nat} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {K : Contract} {s : Scope} {st : SvmState} {entry : Ptr → SolanaM Unit} {tooMany : UInt64} {W : Ptr → Prop}
    {view : SvmState → Prop} (bounds : AgaveTxBounds c ms sg ix) (same : st.mem = (serializeTx c ms sg ix pid).mem)
    (small : n < 2 ^ 64) (long : n ≤ ms.length)
    (v : Verified K (fun _ _ => False) s c st (entry ACC_MEM_LO) W view) :
    Verified (exact n ms K) (fun _ _ => False) s c st (CheckedDispatch.exactly n entry tooMany ACC_MEM_LO) W view := by
  have run := CheckedDispatch.exactly_run (entry := entry) (tooMany := tooMany) bounds same small
  rw [ite_eq_right (Nat.not_lt.mpr long)] at run
  by_cases more : n < ms.length
  · rw [ite_eq_left more] at run
    have off : ¬ (exact n ms K).Enabled (fun _ _ => False) s c.acctOrEmpty := fun h =>
      absurd (exact_enabled.mp h).1 (by omega)
    refine ⟨?_, fun h => absurd h off⟩
    rw [run]
    exact .err off
  · rw [ite_eq_right more] at run
    have count : ms.length = n := by omega
    refine ⟨.of_runs (fun t h => ?_) fun h => ?_, fun h => ?_⟩
    · rw [run] at h
      have w := v.valid
      rw [h] at w
      cases w with
      | ok en _ => exact exact_enabled.mpr ⟨count, en⟩
    · rw [run]
      exact v.valid.success (exact_enabled.mp h).2
    · obtain ⟨r, t, exec, seen⟩ := v.forward (exact_enabled.mp h).2
      exact ⟨r, t, { exec with run := run.trans exec.run }, seen⟩

/-- A declared handler with one written account is enabled exactly when it computes its writes. -/
theorem update_enabled {ι α β : Type} {len : UInt64} {u : LeanSVM.Verify.DslEvent.UpdateEv ι len α β} (safe : u.Safe)
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {index : ι → Fin ms.length} {slot : UInt64} :
    (u.model (Query.inputs c ms sg ix pid index) slot).Enabled (fun _ _ => False) ⟨pid, ms, sg⟩ c.acctOrEmpty ↔
      ∃ r, u.eval (Query.inputs c ms sg ix pid index) slot = .ok r := by
  unfold DslEvent.UpdateEv.model DslEvent.UpdateEv.evalWords
  cases eq : u.eval (Query.inputs c ms sg ix pid index) slot with
  | error e => simp [Query.Update.contract, Contract.Enabled]
  | ok r =>
    obtain ⟨wr, own, fit⟩ := safe _ slot r.1 r.2 eq
    exact ⟨fun _ => ⟨r, rfl⟩, fun _ => Contract.words_enabled wr own fit⟩

theorem update_words {ι α β : Type} {len : UInt64} {u : LeanSVM.Verify.DslEvent.UpdateEv ι len α β}
    {x : Query.Inputs ι} {slot : UInt64} {r : Contract.Words × DslEvent.DeclEvent} (eval : u.eval x slot = .ok r) :
    u.model x slot = .words (x.key u.target) r.1 := by
  unfold DslEvent.UpdateEv.model DslEvent.UpdateEv.evalWords
  rw [eval]
  rfl

/-! ### Op 5 -/

section Cancel
open Percolator.Insurance.Proofs.CancelRun

/-- What Op 5 does to the accounts of any transaction with at least two. -/
abbrev cancelModel (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (two : 2 ≤ ms.length) : Contract :=
  exact 2 ms (cancel.model (Query.inputs c ms sg ix pid (VerifiedHandler.prefixIndex 2 two)) c.slot)

abbrev cancelContract (c : Chain) (pid receipt owner : Pubkey) (sg : List Pubkey) (ix : ByteArray)
    (q : QueueShape := {}) : Contract :=
  cancelModel c pid (cancelMetas receipt owner q) sg ix (by simp [cancelMetas])

/-- When Op 5 computes its writes, and which. -/
theorem cancel_eval {x : Query.Inputs (Fin 2)} {slot : UInt64} {r : Contract.Words × DslEvent.DeclEvent} :
    cancel.toUpdateEv.eval x slot = .ok r ↔ 1 ≤ x.ix.size ∧ (∀ p ∈ cancel.specs, p.2.Sat x p.1) ∧
      byteArrayReadPubkey (x.acct 0).data InsRecOff.owner.toNat = x.key 1 ∧
      byteArrayReadU64 (x.acct 0).data InsRecOff.pendingWithdrawShares.toNat ≠ 0 ∧
      r = (cancelWords slot, cancel.event () slot ()) := by
  refine (cancel.toUpdateEv.eval_ok_iff x slot r.1 r.2).trans ⟨?_, ?_⟩
  · rintro ⟨long, a, read, b, _, words, event⟩
    obtain ⟨sat, _, read⟩ := (VerifiedHandler.guardedRead_eval_ok_iff ..).mp read
    have seen := read_iff.mp read
    exact ⟨long, sat, seen.1, seen.2, Prod.ext words.symm event.symm⟩
  · rintro ⟨long, sat, named, asked, rfl⟩
    exact ⟨long, (), (VerifiedHandler.guardedRead_eval_ok_iff ..).mpr ⟨sat, nofun, read_iff.mpr ⟨named, asked⟩⟩,
      (), rfl, rfl, rfl⟩

variable {pid receipt owner : Pubkey} {c : Chain} {sg : List Pubkey} {ix : ByteArray}

theorem cancel_sat {x : Query.Inputs (Fin 2)} (small : (x.acct 0).data.size < 2 ^ 64) :
    (∀ p ∈ cancel.specs, p.2.Sat x p.1) ↔ x.writable 0 = true ∧ x.signer 1 = true ∧ (x.acct 0).owner = x.pid ∧
      (x.acct 0).data.size = InsReceipt.size.toNat ∧
      (InsReceipt.readBytes (x.acct 0).data).magic = MAGIC_INS_RECPT ∧ (x.acct 0).lamports ≠ 0 := by
  constructor
  · intro sat
    have r := sat _ (.head _)
    have size := r.exactSize _ rfl
    refine ⟨r.writable rfl, (sat _ (.tail _ (.head _))).signer rfl, r.owner, ?_, r.tag _ _ rfl, r.lamports rfl⟩
    have := congrArg UInt64.toNat size
    rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt small] at this
  · rintro ⟨writable, signed, owned, size, tag, funded⟩ p member
    simp only [cancel, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact {
        writable := fun _ => writable
        signer := nofun
        owner := owned
        minSize := fun _ => by
          change _ ≤ UInt64.ofNat (x.acct 0).data.size
          rw [size]
          decide
        magic := nofun
        tag := fun _ _ same => by
          cases same
          exact tag
        lamports := fun _ => funded
        exactSize := fun _ same => by
          cases same
          change UInt64.ofNat (x.acct 0).data.size = _
          rw [size]
          rfl }
    · exact {
        writable := nofun
        signer := fun _ => signed
        owner := trivial
        minSize := fun h => absurd h (by decide)
        magic := nofun
        tag := nofun
        lamports := nofun }

/-- Everything that Op 5 asks for. -/
theorem cancel_enabled {q : QueueShape} (bounds : AgaveTxBounds c (cancelMetas receipt owner q) sg ix)
    (packet : 1 ≤ ix.size) :
    (cancelContract c pid receipt owner sg ix q).Enabled (fun _ _ => False) ⟨pid, cancelMetas receipt owner q, sg⟩
      c.acctOrEmpty ↔ q.extra = [] ∧ metaIsWritable (cancelMetas receipt owner q) receipt = true ∧
    owner ∈ sg ∧ (c.acctOrEmpty receipt).owner = pid ∧
    (c.acctOrEmpty receipt).data.size = InsReceipt.size.toNat ∧
    (recOf c receipt).magic = MAGIC_INS_RECPT ∧ (recOf c receipt).owner = owner ∧
    (recOf c receipt).pending ≠ 0 ∧ (c.acctOrEmpty receipt).lamports ≠ 0 := by
  have small : (c.acctOrEmpty receipt).data.size < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (bounds.2.1 ⟨receipt, q.receipt⟩ (.head _))
  refine exact_enabled.trans ⟨fun ⟨two, on⟩ => ?_, fun ⟨alone, wr, signed, own, size, tag, named, asked, funded⟩ => ?_⟩
  · obtain ⟨r, eval⟩ := (update_enabled cancel_safe).mp on
    obtain ⟨_, sat, named, asked, _⟩ := cancel_eval.mp eval
    obtain ⟨wr, signed, own, size, tag, funded⟩ := (cancel_sat small).mp sat
    exact ⟨List.length_eq_zero_iff.mp (Nat.add_right_cancel (m := 2) two), wr, of_decide_eq_true signed, own, size, tag,
      named, asked, funded⟩
  · refine ⟨by simp [cancelMetas, alone], (update_enabled cancel_safe).mpr ⟨_, cancel_eval.mpr
      ⟨packet, (cancel_sat small).mpr ⟨wr, decide_eq_true signed, own, size, tag, funded⟩, named, asked, rfl⟩⟩⟩

/-- An accepted Op 5 clears the request and sets the start slot, and that is all. -/
theorem cancel_words {ms : List TxAccMeta} {two : 2 ≤ ms.length} {s : Scope} (same : s = ⟨pid, ms, sg⟩)
    (on : (cancelModel c pid ms sg ix two).Enabled (fun _ _ => False) s c.acctOrEmpty) :
    cancelModel c pid ms sg ix two = exact 2 ms (.words (ms[0]'(by omega)).key (cancelWords c.slot)) := by
  subst same
  obtain ⟨r, eval⟩ := (update_enabled cancel_safe).mp (exact_enabled.mp on).2
  refine congrArg (exact 2 ms) ((update_words eval).trans ?_)
  rw [(cancel_eval.mp eval).2.2.2.2]
  rfl

end Cancel

variable {pid receipt owner : Pubkey} {c : Chain} {sg : List Pubkey}

open MathSpecs Percolator.Verify.PromiseDelayedExitFwdKit

/-- Typed view of the `InsPool` fields the exit handlers read (`InsPoolOff`). -/
svm_struct InsPool where
  | magic : u32 @ 0
  | kind : u8 @ 5
  | totalShares : u64 @ 16
  | core : pubkey @ 24
  | market : pubkey @ 88
  | delay : u64 @ 152
  | marketId : u64 @ 160

/-- Cash NAV a queued exit is priced at, by pool kind: saturating `I + F` for insurance (`0`), `B` for a buffer pool. -/
def navRec (k : UInt8) (m : Market) : UInt64 :=
  if k == 0 then InsuranceModule.satAdd64 m.insurance m.insFronted else m.buffer

/-- Saturated `I + F` equals `min (I + F) (2^64 - 1)` and never undercuts unencumbered cash `I`. -/
theorem satAdd64_toNat (a b : UInt64) :
    (InsuranceModule.satAdd64 a b).toNat = min (a.toNat + b.toNat) (2 ^ 64 - 1) := by
  have hmax : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := rfl
  have hb := b.toNat_lt
  have hsub : (0xFFFFFFFFFFFFFFFF - b).toNat = 2 ^ 64 - 1 - b.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hmax]
  unfold InsuranceModule.satAdd64
  split
  · rename_i h
    have hgt : a.toNat > (0xFFFFFFFFFFFFFFFF - b).toNat := UInt64.lt_iff_toNat_lt.mp h
    omega
  · rename_i h
    have hle : a.toNat ≤ (0xFFFFFFFFFFFFFFFF - b).toNat := Nat.not_lt.mp fun hlt => h (UInt64.lt_iff_toNat_lt.mpr hlt)
    have hadd : (a + b).toNat = a.toNat + b.toNat := u64_add_toNat_noWrap (by omega)
    omega

theorem satAdd64_ge_left (a b : UInt64) : a ≤ InsuranceModule.satAdd64 a b := by
  apply UInt64.le_iff_toNat_le.mpr
  rw [satAdd64_toNat]
  have := a.toNat_lt
  omega

/-- The pool and market of an account. -/
abbrev poolOf (c : Chain) (k : Pubkey) : InsPool := InsPool.readBytes (c.acctOrEmpty k).data
abbrev mktOf (c : Chain) (k : Pubkey) : Market := Market.readBytes (c.acctOrEmpty k).data

/-- `RequestWithdraw` accounts: the pool, the writable receipt, its owner and the pool's market. -/
def requestMetas (pool receipt owner mkt : Pubkey) (q : QueueShape := {}) : List TxAccMeta :=
  ⟨pool, q.pool⟩ :: ⟨receipt, q.receipt⟩ :: ⟨owner, q.owner⟩ :: ⟨mkt, q.market⟩ :: q.extra

/-- A reused key does not identify a market without its owner, layout, magic and instance id. -/
def matching (c : Chain) (pool mkt : Pubkey) : Bool :=
  decide ((c.acctOrEmpty mkt).owner = (poolOf c pool).core) &&
  decide (Market.size.toNat ≤ (c.acctOrEmpty mkt).data.size) &&
  (mktOf c mkt).magic == MAGIC_MARKET && (mktOf c mkt).marketId == (poolOf c pool).marketId

def requestCash (c : Chain) (pool mkt : Pubkey) : UInt64 :=
  if matching c pool mkt then navRec (poolOf c pool).kind (mktOf c mkt) else 0

/-- Pre-state bounds for queueing shares. The pool's market is there, and the shares are worth something. -/
structure RequestReady (c : Chain) (pid pool receipt owner mkt : Pubkey) (ix : ByteArray) : Prop where
  tag : byteArrayRead ix 0 = 4
  len : 9 ≤ ix.size
  poolOwn : (c.acctOrEmpty pool).owner = pid
  poolSize : InsPool.size.toNat ≤ (c.acctOrEmpty pool).data.size
  poolMagic : (poolOf c pool).magic = MAGIC_INS_POOL
  market : (poolOf c pool).market = mkt
  delay : 0 < (poolOf c pool).delay
  total : 0 < (poolOf c pool).totalShares
  recOwn : (c.acctOrEmpty receipt).owner = pid
  recSize : (c.acctOrEmpty receipt).data.size = InsReceipt.size.toNat
  recMagic : (recOf c receipt).magic = MAGIC_INS_RECPT
  bound : (recOf c receipt).pool = pool
  mine : (recOf c receipt).owner = owner
  pos : 0 < ixReq ix
  le : ixReq ix ≤ (recOf c receipt).shares
  capFit : floorMulDiv (ixReq ix).toNat (requestCash c pool mkt).toNat (poolOf c pool).totalShares.toNat < 2 ^ 64
  slotFit : c.slot.toNat + (poolOf c pool).delay.toNat < 2 ^ 64
  live : matching c pool mkt = true
  worth : 0 < floorMulDiv (ixReq ix).toNat (requestCash c pool mkt).toNat (poolOf c pool).totalShares.toNat
  poolFunded : (c.acctOrEmpty pool).lamports ≠ 0
  recFunded : (c.acctOrEmpty receipt).lamports ≠ 0

/-- The receipt after a queued request of `ix`'s shares at `c`'s slot, pool and market. -/
def requested (c : Chain) (pool mkt : Pubkey) (ix : ByteArray) (r : InsReceipt) : InsReceipt :=
  { r with pending := ixReq ix, requestSlot := c.slot, unlock := c.slot + (poolOf c pool).delay,
           exitCap := UInt64.ofNat (floorMulDiv (ixReq ix).toNat
             (requestCash c pool mkt).toNat (poolOf c pool).totalShares.toNat) }

def requestFields (r : InsReceipt) := queueFields r.pending r.requestSlot r.unlock r.exitCap

section Request
open Percolator.Insurance.Proofs.RequestRun

/-- What Op 4 does to the accounts of any transaction with at least four. -/
abbrev requestModel (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (four : 4 ≤ ms.length) : Contract :=
  exact 4 ms (request.model (Query.inputs c ms sg ix pid (VerifiedHandler.prefixIndex 4 four)) c.slot)

abbrev requestInput (c : Chain) (pid pool receipt owner mkt : Pubkey) (sg : List Pubkey) (ix : ByteArray)
    (q : QueueShape) : Query.Inputs (Fin 4) :=
  Query.inputs c (requestMetas pool receipt owner mkt q) sg ix pid
    (VerifiedHandler.prefixIndex 4 (by simp [requestMetas]))

abbrev requestContract (c : Chain) (pid pool receipt owner mkt : Pubkey) (sg : List Pubkey) (ix : ByteArray)
    (q : QueueShape := {}) : Contract :=
  requestModel c pid (requestMetas pool receipt owner mkt q) sg ix (by simp [requestMetas])

/-- When Op 4 computes its writes, and which. -/
theorem request_eval {x : Query.Inputs (Fin 4)} {slot : UInt64} {r : Contract.Words × DslEvent.DeclEvent} :
    request.toUpdateEv.eval x slot = .ok r ↔ 9 ≤ x.ix.size ∧ (∀ p ∈ request.specs, p.2.Sat x p.1) ∧
      ∃ a, ReadOk x a ∧ ∃ b, (requestPlan a slot).eval = .ok b ∧
        r = (queueFields a.amount slot b.unlock b.limit, request.event a slot b) := by
  refine (request.toUpdateEv.eval_ok_iff x slot r.1 r.2).trans ⟨?_, ?_⟩
  · rintro ⟨long, a, read, b, plan, words, event⟩
    obtain ⟨sat, _, read⟩ := (VerifiedHandler.guardedRead_eval_ok_iff ..).mp read
    exact ⟨long, sat, a, read_iff.mp read, b, plan, Prod.ext words.symm event.symm⟩
  · rintro ⟨long, sat, a, read, b, plan, rfl⟩
    exact ⟨long, a, (VerifiedHandler.guardedRead_eval_ok_iff ..).mpr ⟨sat, nofun, read_iff.mpr read⟩, b, plan,
      rfl, rfl⟩

variable {q : QueueShape} {pool mkt : Pubkey} {ix : ByteArray}

local notation "rm" => requestMetas pool receipt owner mkt q
local notation "args" => requestInput c pid pool receipt owner mkt sg ix q

/-- The money that the handler counts is the pool's money. -/
theorem money_is {a : RequestRead} (kind : a.kind = (poolOf c pool).kind)
    (insurance : a.insurance = (mktOf c mkt).insurance) (lent : a.lent = (mktOf c mkt).insFronted)
    (buffer : a.buffer = (mktOf c mkt).buffer) (live : matching c pool mkt = true) :
    moneyOf a = (requestCash c pool mkt).toNat := by
  unfold moneyOf requestCash navRec
  rw [ite_eq_left live, kind, insurance, lent, buffer]
  by_cases zero : (poolOf c pool).kind = 0
  · rw [ite_eq_left zero, ite_eq_left (beq_iff_eq.mpr zero), satAdd64_toNat]
  · rw [ite_eq_right zero, ite_eq_right (mt beq_iff_eq.mp zero)]

/-- Issue #238: when `insurance + insFronted ≥ 2^64`, the sum is `0xFFFFFFFFFFFFFFFF` and does not fail, so it never
    blocks a request. -/
theorem nav_ok_overflow_saturates {a : RequestRead} (over : 2 ^ 64 ≤ a.insurance.toNat + a.lent.toNat) :
    (Query.Scalar.satAdd a.insurance a.lent).eval = .ok 0xFFFFFFFFFFFFFFFF := by
  refine sat_iff.mpr ?_
  change 2 ^ 64 - 1 = _
  omega

theorem request_sat (bounds : AgaveTxBounds c rm sg ix) :
    (∀ p ∈ request.specs, p.2.Sat args p.1) ↔
      ((c.acctOrEmpty pool).owner = pid ∧ InsPool.size.toNat ≤ (c.acctOrEmpty pool).data.size ∧
        (poolOf c pool).magic = MAGIC_INS_POOL ∧ (c.acctOrEmpty pool).lamports ≠ 0) ∧
      (metaIsWritable rm receipt = true ∧ (c.acctOrEmpty receipt).owner = pid ∧
        (c.acctOrEmpty receipt).data.size = InsReceipt.size.toNat ∧ (recOf c receipt).magic = MAGIC_INS_RECPT ∧
        (c.acctOrEmpty receipt).lamports ≠ 0) ∧
      owner ∈ sg ∧ Market.size.toNat ≤ (c.acctOrEmpty mkt).data.size ∧ (mktOf c mkt).magic = MAGIC_MARKET := by
  have len (m : TxAccMeta) (member : m ∈ rm) :
      (UInt64.ofNat (c.acctOrEmpty m.key).data.size).toNat = (c.acctOrEmpty m.key).data.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt
      (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (bounds.2.1 m member))]
  have lenP := len ⟨pool, q.pool⟩ (.head _)
  have lenR := len ⟨receipt, q.receipt⟩ (.tail _ (.head _))
  have lenM := len ⟨mkt, q.market⟩ (.tail _ (.tail _ (.tail _ (.head _))))
  constructor
  · intro sat
    have p := sat _ (.head _)
    have r := sat _ (.tail _ (.head _))
    have o := sat _ (.tail _ (.tail _ (.head _)))
    have m := sat _ (.tail _ (.tail _ (.tail _ (.head _))))
    exact ⟨⟨p.owner, lenP ▸ UInt64.le_iff_toNat_le.mp (p.minSize (by decide)), p.tag _ _ rfl, p.lamports rfl⟩,
      ⟨r.writable rfl, r.owner, lenR ▸ congrArg UInt64.toNat (r.exactSize _ rfl), r.tag _ _ rfl, r.lamports rfl⟩,
      of_decide_eq_true (o.signer rfl), lenM ▸ UInt64.le_iff_toNat_le.mp (m.minSize (by decide)), m.tag _ _ rfl⟩
  · rintro ⟨⟨pOwn, pSize, pTag, pFunded⟩, ⟨wr, rOwn, rSize, rTag, rFunded⟩, signed, mSize, mTag⟩ p member
    simp only [request, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact {
        writable := nofun
        signer := nofun
        owner := pOwn
        minSize := fun _ => UInt64.le_iff_toNat_le.mpr (lenP.symm ▸ pSize)
        magic := nofun
        tag := fun _ _ same => by
          cases same
          exact pTag
        lamports := fun _ => pFunded }
    · exact {
        writable := fun _ => wr
        signer := nofun
        owner := rOwn
        minSize := fun _ => UInt64.le_iff_toNat_le.mpr (lenR.symm ▸ Nat.le_of_eq rSize.symm)
        magic := nofun
        tag := fun _ _ same => by
          cases same
          exact rTag
        lamports := fun _ => rFunded
        exactSize := fun _ same => by
          cases same
          exact UInt64.toNat_inj.mp (lenR.trans rSize) }
    · exact {
        writable := nofun
        signer := fun _ => decide_eq_true signed
        owner := trivial
        minSize := fun h => absurd h (by decide)
        magic := nofun
        tag := nofun
        lamports := nofun }
    · exact {
        writable := nofun
        signer := nofun
        owner := trivial
        minSize := fun _ => UInt64.le_iff_toNat_le.mpr (lenM.symm ▸ mSize)
        magic := nofun
        tag := fun _ _ same => by
          cases same
          exact mTag
        lamports := nofun }

/-- What Op 4 writes for a request that is ready. -/
theorem price (bounds : AgaveTxBounds c rm sg ix) (R : RequestReady c pid pool receipt owner mkt ix)
    (auth : owner ∈ sg) (idle : (recOf c receipt).pending = 0) (wr : metaIsWritable rm receipt = true) :
    ∃ ev, request.toUpdateEv.eval args c.slot =
      .ok (requestFields (requested c pool mkt ix (recOf c receipt)), ev) := by
  have live := R.live
  unfold matching at live
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at live
  obtain ⟨⟨⟨core, mSize⟩, mTag⟩, id⟩ := live
  let a : RequestRead := { amount := ixReq ix, delay := (poolOf c pool).delay, kind := (poolOf c pool).kind
                           total := (poolOf c pool).totalShares, insurance := (mktOf c mkt).insurance
                           lent := (mktOf c mkt).insFronted, buffer := (mktOf c mkt).buffer }
  let worth := floorMulDiv (ixReq ix).toNat (requestCash c pool mkt).toNat (poolOf c pool).totalShares.toNat
  let b : RequestPlan := { limit := UInt64.ofNat worth, unlock := c.slot + (poolOf c pool).delay }
  have read : ReadOk args a :=
    ⟨R.bound, R.mine, R.market, core, id, R.delay, idle, R.pos, R.le, rfl⟩
  have limit : b.limit.toNat = worth := UInt64.toNat_ofNat_of_lt' R.capFit
  have plan : (requestPlan a c.slot).eval = .ok b := by
    refine plan_iff.mpr ⟨UInt64.pos_iff_ne_zero.mp R.total, ?_, UInt64.lt_iff_toNat_lt.mpr (limit ▸ R.worth), ?_⟩
    · rw [limit, money_is (c := c) (pool := pool) (mkt := mkt) rfl rfl rfl rfl R.live]
      rfl
    · exact (UInt64.toNat_add ..).trans (Nat.mod_eq_of_lt R.slotFit)
  exact ⟨request.event a c.slot b, request_eval.mpr ⟨R.len, (request_sat bounds).mpr
    ⟨⟨R.poolOwn, R.poolSize, R.poolMagic, R.poolFunded⟩, ⟨wr, R.recOwn, R.recSize, R.recMagic, R.recFunded⟩, auth,
      mSize, mTag⟩, a, read, b, plan, rfl⟩⟩

/-- An accepted Op 4 writes the request and the limit into the receipt, and that is all. -/
theorem request_words (bounds : AgaveTxBounds c rm sg ix) (R : RequestReady c pid pool receipt owner mkt ix)
    (auth : owner ∈ sg) (idle : (recOf c receipt).pending = 0) (wr : metaIsWritable rm receipt = true) :
    requestContract c pid pool receipt owner mkt sg ix q =
      exact 4 rm (.words receipt (requestFields (requested c pool mkt ix (recOf c receipt)))) := by
  obtain ⟨_, eval⟩ := price bounds R auth idle wr
  exact congrArg (exact 4 rm) (update_words eval)

/-- Shares that are worth something have a market. -/
theorem live_of_worth {shares total : Nat}
    (worth : 0 < floorMulDiv shares (requestCash c pool mkt).toNat total) : matching c pool mkt = true := by
  by_cases live : matching c pool mkt = true
  · exact live
  · refine absurd worth ?_
    unfold requestCash
    rw [ite_eq_right live]
    simp [floorMulDiv]

/-- For a request that is ready, only the owner's signature, the receipt's write flag, an open request and more than
    four accounts can still stop Op 4. -/
theorem request_enabled (bounds : AgaveTxBounds c rm sg ix) (R : RequestReady c pid pool receipt owner mkt ix) :
    (requestContract c pid pool receipt owner mkt sg ix q).Enabled (fun _ _ => False) ⟨pid, rm, sg⟩ c.acctOrEmpty ↔
      q.extra = [] ∧ metaIsWritable rm receipt = true ∧ owner ∈ sg ∧ (recOf c receipt).pending = 0 := by
  refine exact_enabled.trans ⟨fun ⟨four, on⟩ => ?_, fun ⟨alone, wr, auth, idle⟩ => ?_⟩
  · obtain ⟨r, eval⟩ := (update_enabled request_safe).mp on
    obtain ⟨_, sat, a, read, _⟩ := request_eval.mp eval
    obtain ⟨_, ⟨wr, _⟩, auth, _⟩ := (request_sat bounds).mp sat
    exact ⟨List.length_eq_zero_iff.mp (Nat.add_right_cancel (m := 4) four), wr, auth, read.pending⟩
  · obtain ⟨ev, eval⟩ := price bounds R auth idle wr
    exact ⟨by simp [requestMetas, alone], (update_enabled request_safe).mpr ⟨_, eval⟩⟩

/-- Everything that Op 4 asks for. -/
theorem request_exactly (bounds : AgaveTxBounds c rm sg ix) (tag : byteArrayRead ix 0 = 4) :
    (requestContract c pid pool receipt owner mkt sg ix q).Enabled (fun _ _ => False) ⟨pid, rm, sg⟩ c.acctOrEmpty ↔
      (q.extra = [] ∧ metaIsWritable rm receipt = true ∧ owner ∈ sg ∧ (recOf c receipt).pending = 0) ∧
        RequestReady c pid pool receipt owner mkt ix := by
  refine ⟨fun on => ?_, fun ⟨h, R⟩ => (request_enabled bounds R).mpr h⟩
  obtain ⟨r, eval⟩ := (update_enabled request_safe).mp (exact_enabled.mp on).2
  obtain ⟨long, sat, a, read, b, plan, _⟩ := request_eval.mp eval
  obtain ⟨⟨pOwn, pSize, pTag, pFunded⟩, ⟨_, rOwn, rSize, rTag, rFunded⟩, _, mSize, mTag⟩ := (request_sat bounds).mp sat
  have live : matching c pool mkt = true := by
    unfold matching
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨⟨read.core, mSize⟩, mTag⟩, read.id⟩
  obtain ⟨some_, limit, positive, unlock⟩ := plan_iff.mp plan
  have value := read.value
  subst value
  rw [money_is (c := c) (pool := pool) (mkt := mkt) rfl rfl rfl rfl live] at limit
  have R : RequestReady c pid pool receipt owner mkt ix :=
    ⟨tag, long, pOwn, pSize, pTag, read.market, read.delay, UInt64.pos_iff_ne_zero.mpr some_, rOwn, rSize, rTag,
      read.pool, read.owner, read.positive, read.held, Nat.lt_of_le_of_lt (Nat.le_of_eq limit.symm) b.limit.toNat_lt,
      Nat.lt_of_le_of_lt (Nat.le_of_eq unlock.symm) b.unlock.toNat_lt, live,
      Nat.lt_of_lt_of_eq (UInt64.lt_iff_toNat_lt.mp positive) limit, pFunded, rFunded⟩
  exact ⟨(request_enabled bounds R).mp on, R⟩

/-! A market account that is gone has no data, so a handler that reads it before it checks the size has no meaning. -/

/-- A read of the market without a check of its size. -/
def unguardedMarketNav : Query (Fin 4) 9 UInt64 := do
  let live := (← Query.same (.owner Request.mkt) (.field Request.pool InsPoolOff.percolatorProg)) &&
    (← Query.size Request.mkt) >= MktOff.size && (← Query.tag Request.mkt MktOff.magic) == MAGIC_MARKET &&
    (← Query.word Request.mkt MktOff.marketId) == (← Query.word Request.pool InsPoolOff.marketId)
  Query.branch live (Query.word Request.mkt MktOff.insurance) (Pure.pure 0)

theorem unguardedMarketNav_unbounded (x : Query.Inputs (Fin 4))
    (reaped : (x.acct Request.mkt).data.size = 0) : ¬ unguardedMarketNav.bounded x := by
  intro h
  simp only [unguardedMarketNav, Bind.bind, Query.bind, Query.same, Query.size, Query.tag,
    Query.Fits, AccountRegion.fits, reaped] at h
  exact absurd (h.2 _ rfl |>.2 _ rfl |>.1) (by decide)

/-- With a market that is gone the unguarded read has no meaning, while Op 4 stays bounded. -/
theorem reaped_market_bounded_gap (reaped : c.accts mkt = none) (len : 9 ≤ ix.size) :
    ¬ unguardedMarketNav.bounded args ∧ request.toUpdateEv.read.bounded args :=
  ⟨unguardedMarketNav_unbounded args (by
      change (c.acctOrEmpty mkt).data.size = 0
      simp [Chain.acctOrEmpty, reaped]),
    request_bounded args len⟩

end Request

open scoped LeanSVM.Verify.Query
open ConstructiveChainAuto
variable {q : QueueShape}
variable {pool mkt : Pubkey} {ix : ByteArray}

section CloseReceipt

theorem close_bounded : closeAction.Bounded := by
  intro x _
  simp only [closeAction, closeQuery, Query.bounded_bind, Pure.pure, Query.check,
    Query.same, Query.Key.fits, Query.size, Query.writable, Query.signer, Query.tag, Query.word,
    Query.succeeds_test, Except.ok.injEq, true_and, and_true, forall_const, implies_true,
    forall_eq', decide_eq_true_eq, beq_iff_eq, Query.Fits, AccountRegion.fits]
  intro _ _ _ _ _ hsz
  refine ⟨Nat.le_trans (by decide) (UInt64.le_iff_toNat_le.mp (UInt64.le_of_eq hsz.symm)),
    fun _ => ⟨Nat.le_trans (by decide) (UInt64.le_iff_toNat_le.mp (UInt64.le_of_eq hsz.symm)),
      fun _ => Nat.le_trans (by decide) (UInt64.le_iff_toNat_le.mp (UInt64.le_of_eq hsz.symm))⟩⟩

theorem close_layout : closeAction.Safe := by
  intro x slot fs h
  obtain ⟨_, _, _, read, _, _, rfl⟩ := (Query.Close.eval_ok ..).mp h
  svm_query_ok [closeAction, closeQuery] at read
  obtain ⟨ne, wrR, wrO, _, own, sz, _⟩ := read
  have size : InsRecOff.size.toNat ≤ (x.acct ClosePos.receipt).data.size := by
    rw [← sz, UInt64.toNat_ofNat']
    exact Nat.mod_le _ _
  have ne' : x.key ClosePos.receipt ≠ x.key ClosePos.owner :=
    fun h => Bool.noConfusion ((congrArg (!·) (decide_eq_true h)).symm.trans ne)
  refine ⟨ne', wrR, wrO, of_decide_eq_true own, fun f hf => Nat.le_trans ?_ size⟩
  revert f
  simp [closeAction, closeWrites, Writes.put, Writes.nil]
  decide

def closeIndex (q : QueueShape) : ClosePos → Fin (q.extra.length + 2)
  | .receipt => ⟨0, by omega⟩
  | .owner => ⟨1, by omega⟩

abbrev closeInput (c : Chain) (pid receipt owner : Pubkey) (sg : List Pubkey) (ix : ByteArray)
    (q : QueueShape) := Query.inputs c (cancelMetas receipt owner q) sg ix pid (closeIndex q)

abbrev closeContract (c : Chain) (pid receipt owner : Pubkey) (sg : List Pubkey) (ix : ByteArray)
    (q : QueueShape := {}) :=
  closeAction.model (closeInput c pid receipt owner sg ix q) 0

local notation "cm" => cancelMetas receipt owner q
local notation "cargs" => closeInput c pid receipt owner sg ix q

theorem close_reaped (ok : ∃ fs, closeAction.eval cargs 0 = .ok fs) :
    (closeContract c pid receipt owner sg ix q).commit ⟨pid, cm, sg⟩ c receipt = none :=
  closeAction.reaped close_layout (c := c) (ms := cm) (sg := sg) (ix := ix) (pid := pid) (closeIndex q) 0 ok

theorem close_credit (ok : ∃ fs, closeAction.eval cargs 0 = .ok fs)
    (live : (c.acctOrEmpty owner).lamports + (c.acctOrEmpty receipt).lamports ≠ 0) :
    (closeContract c pid receipt owner sg ix q).commit ⟨pid, cm, sg⟩ c owner =
      some { c.acctOrEmpty owner with
        lamports := (c.acctOrEmpty owner).lamports + (c.acctOrEmpty receipt).lamports } := by
  obtain ⟨fs, eq⟩ := ok
  obtain ⟨ne, _, wrO, _, _⟩ := close_layout cargs 0 fs eq
  change receipt ≠ owner at ne
  change metaIsWritable cm owner = true at wrO
  dsimp only [closeContract, Query.Close.model]
  rw [eq]
  change (Query.Close.contract receipt owner (c.acctOrEmpty receipt).lamports (.ok fs)).commit ⟨pid, cm, sg⟩ c owner = _
  have untouched : ∀ (ws : Contract.Words) (m : Pubkey → ChainAcct),
      (Contract.words receipt ws).apply m owner = m owner := by
    intro ws
    induction ws with
    | nil =>
      intro m
      rfl
    | cons _ _ ih =>
      intro m
      simp only [Contract.words, Contract.apply]
      rw [ih]
      simp only [ne.symm, ↓reduceIte]
  have live' : ((c.acctOrEmpty owner).lamports + (c.acctOrEmpty receipt).lamports == 0) = false :=
    beq_false_of_ne live
  simp only [Query.Close.contract, Contract.commit, Contract.apply, wrO, ↓reduceIte,
    ne.symm, untouched fs c.acctOrEmpty, live', Bool.false_eq_true]

theorem close_ledger {pda : Pubkey → Pubkey → Prop} {s : Scope} {next : Chain} {ok : Bool}
    (run : (closeContract c pid receipt owner sg ix q).Outcome pda s c ok next.accts)
    (token : s.program ≠ splTokenProgId) (initial : LedgerFunds c) : LedgerFunds next :=
  closeAction.ledger cargs 0 run token initial

theorem close_enabled (S : StrictInput.Prefix 2 c cm sg ix pid) :
    (closeContract c pid receipt owner sg ix q).Enabled (fun _ _ => False) ⟨pid, cm, sg⟩ c.acctOrEmpty ↔
      1 ≤ ix.size ∧ (c.acctOrEmpty owner).lamports.toNat + (c.acctOrEmpty receipt).lamports.toNat < 2 ^ 64 ∧
      receipt ≠ owner ∧ metaIsWritable cm receipt = true ∧ metaIsWritable cm owner = true ∧ owner ∈ sg ∧
      (c.acctOrEmpty receipt).owner = pid ∧ (c.acctOrEmpty receipt).data.size = InsReceipt.size.toNat ∧
      (recOf c receipt).magic = MAGIC_INS_RECPT ∧ (recOf c receipt).owner = owner ∧
      (recOf c receipt).shares = 0 := by
  refine (Query.Close.enabled closeAction close_layout (c := c) (ms := cm)
    (sg := sg) (ix := ix) (pid := pid) (closeIndex q) 0).trans ?_
  constructor
  · rintro ⟨fs, ok⟩
    obtain ⟨hLen, hLam, _, read, _, _, _⟩ := (Query.Close.eval_ok ..).mp ok
    svm_query_ok [closeAction, closeQuery] at read
    obtain ⟨ne, wrR, wrO, auth, own, sz, mag, mine, sh⟩ := read
    have recLen : (c.acctOrEmpty receipt).data.size = InsReceipt.size.toNat := by
      have lt64 : (c.acctOrEmpty receipt).data.size < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (S.bounds.2.1 ⟨receipt, q.receipt⟩ List.mem_cons_self)
      change UInt64.ofNat (c.acctOrEmpty receipt).data.size = InsRecOff.size at sz
      have := congrArg UInt64.toNat sz
      have eq : (c.acctOrEmpty receipt).data.size = InsRecOff.size.toNat := by
        simpa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt lt64] using this
      exact eq
    have ne' : receipt ≠ owner :=
      fun h => Bool.noConfusion ((congrArg (!·) (decide_eq_true h)).symm.trans ne)
    exact ⟨hLen, hLam, ne', wrR, wrO,
      of_decide_eq_true auth, of_decide_eq_true own, recLen, mag, of_decide_eq_true mine, sh⟩
  · rintro ⟨hLen, hLam, ne, wrR, wrO, auth, own, recLen, mag, mine, sh⟩
    refine ⟨closeWrites.words, (Query.Close.eval_ok ..).mpr ⟨hLen, hLam, (), ?_, (), rfl, rfl⟩⟩
    svm_query_ok [closeAction, closeQuery]
    have ne' : (!decide (receipt = owner)) = true := congrArg (!·) (decide_eq_false ne)
    refine ⟨ne', wrR, wrO,
      decide_eq_true auth, decide_eq_true own, ?_, mag, decide_eq_true mine, sh⟩
    change UInt64.ofNat (c.acctOrEmpty receipt).data.size = _
    rw [recLen]
    rfl

end CloseReceipt

section Withdraw

open WithdrawPos

private theorem poolCashOff_bound (k : UInt8) : (poolCashOff k).toNat + 8 ≤ MktOff.size.toNat := by
  unfold poolCashOff
  split
  all_goals decide

theorem withdraw_bounded (k : UInt8) : (withdrawAction k).Bounded := by
  intro x _
  svm_query_bounds [withdrawAction, withdrawQuery, queryIsTokenProg]
  exact Nat.le_trans (poolCashOff_bound k) (UInt64.le_iff_toNat_le.mp (by assumption))

theorem withdraw_layout (k : UInt8) : (withdrawAction k).Safe := by
  intro x slot a b fs₁ fs₂ h
  obtain ⟨_, hRead, _, hF1, hF2⟩ := (Query.CpiUpdate2.eval_ok ..).mp h
  svm_query_ok [withdrawAction, withdrawQuery, queryIsTokenProg] at hRead
  obtain ⟨ne, wrP, wrR, _, ⟨ownP, szP, _⟩, _, _, _, _, ownR, szR, _⟩ := hRead
  have ne' : x.key .pool ≠ x.key .receipt :=
    fun heq => Bool.noConfusion ((congrArg (!·) (decide_eq_true heq)).symm.trans ne)
  have pSize : InsPoolOff.size.toNat ≤ (x.acct .pool).data.size := by
    have hle := UInt64.le_iff_toNat_le.mp szP
    rw [UInt64.toNat_ofNat'] at hle
    exact Nat.le_trans hle (Nat.mod_le _ _)
  have rSize : InsRecOff.size.toNat ≤ (x.acct .receipt).data.size := by
    have hle := UInt64.le_iff_toNat_le.mp (UInt64.le_of_eq szR.symm)
    rw [UInt64.toNat_ofNat'] at hle
    exact Nat.le_trans hle (Nat.mod_le _ _)
  refine ⟨ne', wrP, of_decide_eq_true ownP, ?_, wrR, of_decide_eq_true ownR, ?_⟩
  · intro f hf
    rw [← hF1] at hf
    refine Nat.le_trans ?_ pSize
    revert f
    simp [withdrawAction, withdrawPoolWrites, Writes.put, Writes.nil]
    decide
  · intro f hf
    rw [← hF2] at hf
    refine Nat.le_trans ?_ rSize
    revert f
    simp [withdrawAction, withdrawReceiptWrites, Writes.put, Writes.nil]
    decide

open LeanSVM.Verify.Query in
/-- Unguarded Op 2 (`Withdraw`) query (issue #235 negative control): reads `MktOff.magic` and
    `MktOff.marketId` without branching on `size .mkt >= MktOff.size` first. -/
def unguardedWithdrawQuery (kind : UInt8) : LeanSVM.Verify.Query WithdrawPos 9 WithdrawRead := do
  check (!(← same (.account .pool) (.account .receipt))) PErr.aliasedAccounts
  check (← writable .pool) Err.invalidAccountData
  check (← writable .receipt) Err.invalidAccountData
  check (← signer .owner) Err.missingRequiredSignature
  specialize (do
    check (← same (.owner .pool) .program) Err.illegalOwner
    check ((← size .pool) >= InsPoolOff.size) Err.invalidAccountData
    check ((← tag .pool InsPoolOff.magic) == MAGIC_INS_POOL) PErr.invalidMagic)
    (fun p => checkInsPool (p.slot .pool) p.pid) rfl
  check (← same (.account .core) (.field .pool InsPoolOff.percolatorProg)) IErr.progMismatch
  check (← same (.account .dex) (.field .pool InsPoolOff.dex)) IErr.dexMismatch
  check (← same (.account .mkt) (.field .pool InsPoolOff.market)) IErr.mktMismatch
  check (← same (.account .mint) (.field .pool InsPoolOff.quoteMint)) IErr.mintMismatch
  check (← same (.owner .receipt) .program) Err.illegalOwner
  check ((← size .receipt) == InsRecOff.size) Err.invalidAccountData
  check ((← tag .receipt InsRecOff.magic) == MAGIC_INS_RECPT) PErr.invalidMagic
  check (← same (.field .receipt InsRecOff.pool) (.account .pool)) IErr.poolMismatch
  check (← same (.field .receipt InsRecOff.owner) (.account .owner)) PErr.ownerMismatch
  let burn ← arg 1
  let ixL ← ixLen
  let minPayout ← branch (ixL == 17) (argAt 9) (Pure.pure 0)
  check (burn > 0) PErr.invalidParams
  let curSh ← word .receipt InsRecOff.shares
  let totSh ← word .pool InsPoolOff.totalShares
  check (curSh <= totSh) PErr.nonzeroState
  check (burn <= curSh) PErr.insufficientFunds
  check (totSh > 0) PErr.nonzeroState
  let cd ← word .pool InsPoolOff.cooldownSlots
  let depSlot ← word .receipt InsRecOff.lastDepositSlot
  let delay ← word .pool InsPoolOff.withdrawDelaySlots
  let pendingSh ← word .receipt InsRecOff.pendingWithdrawShares
  let oldReqSlot ← word .receipt InsRecOff.withdrawRequestSlot
  let unlockSlot ← word .receipt InsRecOff.withdrawUnlockSlot
  let exitCap ← word .receipt InsRecOff.exitCapPayout
  let oldMin ← word .receipt InsRecOff.minShares
  let bump ← byte .pool InsPoolOff.bump
  let live := (← same (.owner .mkt) (.account .core)) && (← size .mkt) >= MktOff.size &&
    (← tag .mkt MktOff.magic) == MAGIC_MARKET &&
    (← word .mkt MktOff.marketId) == (← word .pool InsPoolOff.marketId)
  let ins ← branch live (word .mkt (poolCashOff kind)) (Pure.pure 0)
  let wDex ← writable .dex
  let wMkt ← writable .mkt
  let wDest ← writable .dest
  let wVault ← writable .vault
  let tokOk ← queryIsTokenProg .token
  return ⟨burn, minPayout, curSh, totSh, cd, depSlot, delay, pendingSh, oldReqSlot, unlockSlot, exitCap,
    oldMin, ins, bump, wDex, wMkt, wDest, wVault, tokOk⟩

def unguardedWithdrawAction (kind : UInt8) :
    Query.CpiUpdate2 WithdrawPos 9 WithdrawRead WithdrawPlan :=
  { withdrawAction kind with read := unguardedWithdrawQuery kind }

/-- Issue #235 negative witness: removing the `size .mkt >= MktOff.size` branch causes
    `unguardedWithdrawAction` to fail `CpiUpdate2.Bounded` on any valid withdrawal against a
    0-byte (reaped) market account, whereas `withdrawAction` stays bounded. -/
theorem unguardedWithdraw_reaped_not_bounded (k : UInt8) (x : Query.Inputs WithdrawPos)
    (len : 9 ≤ x.ix.size) (reaped : (x.acct .mkt).data.size = 0)
    (ne : x.key .pool ≠ x.key .receipt)
    (wrP : x.writable .pool = true) (wrR : x.writable .receipt = true) (auth : x.signer .owner = true)
    (ownP : (x.acct .pool).owner = x.pid) (szP : UInt64.ofNat (x.acct .pool).data.size ≥ InsPoolOff.size)
    (magP : byteArrayReadU32 (x.acct .pool).data InsPoolOff.magic.toNat = MAGIC_INS_POOL)
    (coreEq : x.key .core = byteArrayReadPubkey (x.acct .pool).data InsPoolOff.percolatorProg.toNat)
    (dexEq : x.key .dex = byteArrayReadPubkey (x.acct .pool).data InsPoolOff.dex.toNat)
    (mktEq : x.key .mkt = byteArrayReadPubkey (x.acct .pool).data InsPoolOff.market.toNat)
    (mintEq : x.key .mint = byteArrayReadPubkey (x.acct .pool).data InsPoolOff.quoteMint.toNat)
    (ownR : (x.acct .receipt).owner = x.pid) (szR : UInt64.ofNat (x.acct .receipt).data.size = InsRecOff.size)
    (magR : byteArrayReadU32 (x.acct .receipt).data InsRecOff.magic.toNat = MAGIC_INS_RECPT)
    (recPool : byteArrayReadPubkey (x.acct .receipt).data InsRecOff.pool.toNat = x.key .pool)
    (recOwn : byteArrayReadPubkey (x.acct .receipt).data InsRecOff.owner.toNat = x.key .owner)
    (burnPos : byteArrayReadU64 x.ix 1 > 0)
    (curLe : byteArrayReadU64 (x.acct .receipt).data InsRecOff.shares.toNat ≤
      byteArrayReadU64 (x.acct .pool).data InsPoolOff.totalShares.toNat)
    (burnLe : byteArrayReadU64 x.ix 1 ≤ byteArrayReadU64 (x.acct .receipt).data InsRecOff.shares.toNat)
    (totPos : byteArrayReadU64 (x.acct .pool).data InsPoolOff.totalShares.toNat > 0) :
    ¬ (unguardedWithdrawAction k).Bounded ∧ (withdrawAction k).read.bounded x := by
  refine ⟨fun hB => ?_, withdraw_bounded k x len⟩
  have h := hB x len
  dsimp only [unguardedWithdrawAction, unguardedWithdrawQuery] at h
  simp only [Query.specialize, Query.bounded_bind, Query.query_bind, queryIsTokenProg, Pure.pure,
    Query.pure, Query.check, Query.same, Query.Key.fits, Query.Key.get, Query.size, Query.writable,
    Query.signer, Query.tag, Query.word, Query.byte, Query.arg, Query.ixLen, Query.argAt,
    Query.branch, Query.succeeds_test, Except.ok.injEq, true_and, and_true, forall_const,
    implies_true, forall_eq', exists_eq_left', Query.exists_unit, decide_eq_true_eq, beq_iff_eq] at h
  have ne' : (!decide (x.key .pool = x.key .receipt)) = true := congrArg (!·) (decide_eq_false ne)
  have h1 := ((h ne' wrP wrR auth).2 ⟨decide_eq_true ownP, szP, magP⟩).2 (decide_eq_true coreEq)
    |>.2 (decide_eq_true dexEq) |>.2 (decide_eq_true mktEq) |>.2 (decide_eq_true mintEq)
    (decide_eq_true ownR) szR |>.2 magR |>.2 (decide_eq_true recPool) |>.2 (decide_eq_true recOwn)
  have hMin : ∃ mp : UInt64,
      (if UInt64.ofNat x.ix.size = 17 then (Except.ok (byteArrayReadU64 x.ix (UInt64.toNat 9)) : Except UInt64 UInt64)
        else Except.ok 0) = Except.ok mp := by
    split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  obtain ⟨mp, hmp⟩ := hMin
  obtain ⟨_, _, _, _, _, _, _, _, _, h2, _⟩ := (h1.2 mp hmp burnPos).2.2 curLe burnLe totPos
  simp only [Query.Fits, AccountRegion.fits, reaped] at h2
  exact absurd h2 (by decide)

private def witnessPoolByte (i : Fin 168) : UInt8 :=
  match i.val with
  | 0 => (MAGIC_INS_POOL &&& 0xFF).toUInt8
  | 1 => ((MAGIC_INS_POOL >>> 8) &&& 0xFF).toUInt8
  | 2 => ((MAGIC_INS_POOL >>> 16) &&& 0xFF).toUInt8
  | 3 => ((MAGIC_INS_POOL >>> 24) &&& 0xFF).toUInt8
  | 16 => 1
  | _ => 0

private def witnessRecByte (i : Fin 136) : UInt8 :=
  match i.val with
  | 0 => (MAGIC_INS_RECPT &&& 0xFF).toUInt8
  | 1 => ((MAGIC_INS_RECPT >>> 8) &&& 0xFF).toUInt8
  | 2 => ((MAGIC_INS_RECPT >>> 16) &&& 0xFF).toUInt8
  | 3 => ((MAGIC_INS_RECPT >>> 24) &&& 0xFF).toUInt8
  | 8 => 1
  | _ => 0

private def witnessPoolData : ByteArray := ByteArray.mk (Array.ofFn witnessPoolByte)
private def witnessRecData : ByteArray := ByteArray.mk (Array.ofFn witnessRecByte)
private def witnessIx : ByteArray := ByteArray.mk #[2, 1, 0, 0, 0, 0, 0, 0, 0]

private theorem witness_read_ofFn {n : Nat} {f : Fin n → UInt8} (k : Nat) (hk : k < n) :
    byteArrayRead (ByteArray.mk (Array.ofFn f)) k = f ⟨k, hk⟩ := by
  simp only [byteArrayRead, ByteArray.size, Array.size_ofFn, hk, ↓reduceDIte]
  exact Array.getElem_ofFn (h := by simp [hk])

/-- Unconditional `#235` negative theorem: `unguardedWithdrawAction` is NOT `CpiUpdate2.Bounded`. -/
theorem unguardedWithdraw_not_bounded (k : UInt8) : ¬ (unguardedWithdrawAction k).Bounded := by
  let pk0 : Pubkey := ⟨0, 0, 0, 0⟩
  let pk1 : Pubkey := ⟨1, 0, 0, 0⟩
  let x : Query.Inputs WithdrawPos := {
    key := fun i => match i with | .receipt => pk1 | _ => pk0
    acct := fun i => match i with
      | .pool => ⟨pk0, pk0, 1, witnessPoolData, false⟩
      | .receipt => ⟨pk1, pk0, 1, witnessRecData, false⟩
      | _ => ⟨pk0, pk0, 0, ByteArray.empty, false⟩
    writable := fun _ => true
    signer := fun _ => true
    ix := witnessIx
    pid := pk0
  }
  have rdP (i : Nat) (hi : i < 168) : byteArrayRead witnessPoolData i = witnessPoolByte ⟨i, hi⟩ :=
    witness_read_ofFn i hi
  have rdR (i : Nat) (hi : i < 136) : byteArrayRead witnessRecData i = witnessRecByte ⟨i, hi⟩ :=
    witness_read_ofFn i hi
  have szP : UInt64.ofNat witnessPoolData.size ≥ InsPoolOff.size := by
    have : witnessPoolData.size = 168 := Array.size_ofFn
    rw [this]
    decide
  have szR : UInt64.ofNat witnessRecData.size = InsRecOff.size := by
    have : witnessRecData.size = 136 := Array.size_ofFn
    rw [this]
    rfl
  have magP : byteArrayReadU32 witnessPoolData InsPoolOff.magic.toNat = MAGIC_INS_POOL := by
    change byteArrayReadU32 witnessPoolData 0 = MAGIC_INS_POOL
    unfold byteArrayReadU32
    rw [rdP 0 (by decide), rdP 1 (by decide), rdP 2 (by decide), rdP 3 (by decide)]
    decide
  have magR : byteArrayReadU32 witnessRecData InsRecOff.magic.toNat = MAGIC_INS_RECPT := by
    change byteArrayReadU32 witnessRecData 0 = MAGIC_INS_RECPT
    unfold byteArrayReadU32
    rw [rdR 0 (by decide), rdR 1 (by decide), rdR 2 (by decide), rdR 3 (by decide)]
    decide
  have rdP0 (i : Nat) (h1 : 24 ≤ i) (h2 : i < 168) : byteArrayRead witnessPoolData i = 0 := by
    rw [rdP i h2]
    simp only [witnessPoolByte]
    split
    all_goals try omega
    rfl
  have rdR0 (i : Nat) (h1 : 16 ≤ i) (h2 : i < 136) : byteArrayRead witnessRecData i = 0 := by
    rw [rdR i h2]
    simp only [witnessRecByte]
    split
    all_goals try omega
    rfl
  have word0 {b : ByteArray} {o : Nat} (h : ∀ j < 8, byteArrayRead b (o + j) = 0) :
      byteArrayReadU64 b o = 0 := by
    unfold byteArrayReadU64 byteArrayReadU32
    have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    have h2 := h 2 (by decide)
    have h3 := h 3 (by decide)
    have h4 := h 4 (by decide)
    have h5 := h 5 (by decide)
    have h6 := h 6 (by decide)
    have h7 := h 7 (by decide)
    rw [show o + 0 = o from rfl] at h0
    rw [show o + 4 + 1 = o + 5 from by omega, show o + 4 + 2 = o + 6 from by omega,
      show o + 4 + 3 = o + 7 from by omega, h0, h1, h2, h3, h4, h5, h6, h7]
    rfl
  have pkP (o : UInt64) (ho : 24 ≤ o.toNat ∧ o.toNat + 32 ≤ 168) :
      byteArrayReadPubkey witnessPoolData o.toNat = pk0 := by
    unfold byteArrayReadPubkey
    rw [word0 fun j hj => rdP0 _ (by omega) (by omega),
      word0 fun j hj => rdP0 _ (by omega) (by omega),
      word0 fun j hj => rdP0 _ (by omega) (by omega),
      word0 fun j hj => rdP0 _ (by omega) (by omega)]
  have pkR (o : UInt64) (ho : 16 ≤ o.toNat ∧ o.toNat + 32 ≤ 136) :
      byteArrayReadPubkey witnessRecData o.toNat = pk0 := by
    unfold byteArrayReadPubkey
    rw [word0 fun j hj => rdR0 _ (by omega) (by omega),
      word0 fun j hj => rdR0 _ (by omega) (by omega),
      word0 fun j hj => rdR0 _ (by omega) (by omega),
      word0 fun j hj => rdR0 _ (by omega) (by omega)]
  have tot1 : byteArrayReadU64 witnessPoolData InsPoolOff.totalShares.toNat = 1 := by
    change byteArrayReadU64 witnessPoolData 16 = 1
    unfold byteArrayReadU64 byteArrayReadU32
    rw [rdP 16 (by decide), rdP 17 (by decide), rdP 18 (by decide), rdP 19 (by decide),
      rdP 20 (by decide), rdP 21 (by decide), rdP 22 (by decide), rdP 23 (by decide)]
    decide
  have sh1 : byteArrayReadU64 witnessRecData InsRecOff.shares.toNat = 1 := by
    change byteArrayReadU64 witnessRecData 8 = 1
    unfold byteArrayReadU64 byteArrayReadU32
    rw [rdR 8 (by decide), rdR 9 (by decide), rdR 10 (by decide), rdR 11 (by decide),
      rdR 12 (by decide), rdR 13 (by decide), rdR 14 (by decide), rdR 15 (by decide)]
    decide
  have hCurLe : byteArrayReadU64 witnessRecData InsRecOff.shares.toNat ≤
      byteArrayReadU64 witnessPoolData InsPoolOff.totalShares.toNat := by
    rw [sh1, tot1]
    exact UInt64.le_refl _
  have hBurnLe : byteArrayReadU64 witnessIx 1 ≤
      byteArrayReadU64 witnessRecData InsRecOff.shares.toNat := by
    rw [sh1]
    decide
  have hTotPos : byteArrayReadU64 witnessPoolData InsPoolOff.totalShares.toNat > 0 := by
    rw [tot1]
    decide
  exact (unguardedWithdraw_reaped_not_bounded k x (by decide) rfl (by decide) rfl rfl rfl rfl
    szP magP (pkP _ (by decide)).symm (pkP _ (by decide)).symm (pkP _ (by decide)).symm
    (pkP _ (by decide)).symm rfl szR magR (pkR _ (by decide)) (pkR _ (by decide))
    (by decide) hCurLe hBurnLe hTotPos).1

/-- Account-meta shape for Op 2 (`Withdraw`): 10 required accounts plus arbitrary trailing accounts. -/
structure WithdrawShape where
  pool : Bool := true
  receipt : Bool := true
  owner : Bool := false
  dex : Bool := true
  mkt : Bool := true
  dest : Bool := true
  mint : Bool := false
  vault : Bool := true
  token : Bool := false
  core : Bool := false
  extra : List TxAccMeta := []

def withdrawMetas (pool receipt owner dex mkt dest mint vault token core : Pubkey)
    (w : WithdrawShape := {}) : List TxAccMeta :=
  ⟨pool, w.pool⟩ :: ⟨receipt, w.receipt⟩ :: ⟨owner, w.owner⟩ :: ⟨dex, w.dex⟩ :: ⟨mkt, w.mkt⟩ ::
  ⟨dest, w.dest⟩ :: ⟨mint, w.mint⟩ :: ⟨vault, w.vault⟩ :: ⟨token, w.token⟩ :: ⟨core, w.core⟩ :: w.extra

def withdrawIndex (w : WithdrawShape) : WithdrawPos → Fin (w.extra.length + 10)
  | .pool => ⟨0, by omega⟩
  | .receipt => ⟨1, by omega⟩
  | .owner => ⟨2, by omega⟩
  | .dex => ⟨3, by omega⟩
  | .mkt => ⟨4, by omega⟩
  | .dest => ⟨5, by omega⟩
  | .mint => ⟨6, by omega⟩
  | .vault => ⟨7, by omega⟩
  | .token => ⟨8, by omega⟩
  | .core => ⟨9, by omega⟩

abbrev withdrawInput (c : Chain) (pid pool receipt owner dex mkt dest mint vault token core : Pubkey)
    (sg : List Pubkey) (ix : ByteArray) (w : WithdrawShape) :=
  Query.inputs c (withdrawMetas pool receipt owner dex mkt dest mint vault token core w) sg ix pid
    (withdrawIndex w)

abbrev withdrawLocalContract (c : Chain) (pid pool receipt owner dex mkt dest mint vault token core : Pubkey)
    (sg : List Pubkey) (ix : ByteArray) (w : WithdrawShape := {}) :=
  (withdrawAction (poolOf c pool).kind).localModel
    (withdrawInput c pid pool receipt owner dex mkt dest mint vault token core sg ix w) c.slot

abbrev poolDex (c : Chain) (pool : Pubkey) : Pubkey :=
  byteArrayReadPubkey (c.acctOrEmpty pool).data InsPoolOff.dex.toNat

abbrev poolMint (c : Chain) (pool : Pubkey) : Pubkey :=
  byteArrayReadPubkey (c.acctOrEmpty pool).data InsPoolOff.quoteMint.toNat

abbrev poolCooldown (c : Chain) (pool : Pubkey) : UInt64 :=
  byteArrayReadU64 (c.acctOrEmpty pool).data InsPoolOff.cooldownSlots.toNat

abbrev poolBump (c : Chain) (pool : Pubkey) : UInt8 :=
  byteArrayRead (c.acctOrEmpty pool).data InsPoolOff.bump.toNat

/-- Live unencumbered cash backing a withdrawal: `mkt.insurance` for insurance pools, `mkt.buffer`
    for buffer pools, or `0` if the market is closed/reaped or belongs to a different instance. -/
def withdrawCash (c : Chain) (pool mkt : Pubkey) : UInt64 :=
  if matching c pool mkt then
    byteArrayReadU64 (c.acctOrEmpty mkt).data (poolCashOff (poolOf c pool).kind).toNat
  else 0

/-- Queued pro-rata cap on delayed pools (`delay > 0`), or `UInt64.max` on instant pools (`delay = 0`). -/
def withdrawCapLimit (c : Chain) (pool receipt : Pubkey) (ix : ByteArray) : UInt64 :=
  if (poolOf c pool).delay > 0 then
    UInt64.ofNat (floorMulDiv (ixReq ix).toNat (recOf c receipt).exitCap.toNat (recOf c receipt).pending.toNat)
  else 0xFFFFFFFFFFFFFFFF

/-- Live pro-rata cash value of burning `ixReq ix` shares. -/
def withdrawLivePayout (c : Chain) (pool mkt : Pubkey) (ix : ByteArray) : UInt64 :=
  UInt64.ofNat (floorMulDiv (ixReq ix).toNat (withdrawCash c pool mkt).toNat (poolOf c pool).totalShares.toNat)

/-- Final withdrawal payout: `min livePayout capLimit` (`livePayout` on instant pools). -/
def withdrawPayout (c : Chain) (pool receipt mkt : Pubkey) (ix : ByteArray) : UInt64 :=
  if withdrawLivePayout c pool mkt ix ≤ withdrawCapLimit c pool receipt ix then
    withdrawLivePayout c pool mkt ix
  else withdrawCapLimit c pool receipt ix

/-- Optional slippage floor (`ix[9..17]` when `17 ≤ ix.size`, otherwise `0`). -/
def withdrawMinPayout (ix : ByteArray) : UInt64 :=
  if 17 ≤ ix.size then byteArrayReadU64 ix 9 else 0

/-- On an instant pool (`delay = 0`), there is no exit-cap haircut: payout equals `withdrawLivePayout`. -/
theorem withdraw_payout_instant (h0 : (poolOf c pool).delay = 0) (receipt mkt : Pubkey) (ix : ByteArray) :
    withdrawPayout c pool receipt mkt ix = withdrawLivePayout c pool mkt ix := by
  have hnot : ¬ ((poolOf c pool).delay > 0) := by
    rw [h0]
    decide
  have hle : withdrawLivePayout c pool mkt ix ≤ 0xFFFFFFFFFFFFFFFF :=
    UInt64.le_iff_toNat_le.mpr (Nat.le_pred_of_lt (withdrawLivePayout c pool mkt ix).toNat_lt)
  simp only [withdrawPayout, withdrawCapLimit, hnot, ↓reduceIte, hle]

/-- Decoded `WithdrawRead` snapshot corresponding to a valid chain state. -/
def withdrawReadOf (c : Chain) (pool receipt dex mkt dest vault token : Pubkey)
    (ix : ByteArray) (wm : List TxAccMeta) : WithdrawRead :=
  ⟨ixReq ix, withdrawMinPayout ix, (recOf c receipt).shares, (poolOf c pool).totalShares,
    poolCooldown c pool, (recOf c receipt).depositSlot, (poolOf c pool).delay,
    (recOf c receipt).pending, (recOf c receipt).requestSlot, (recOf c receipt).unlock,
    (recOf c receipt).exitCap, (recOf c receipt).minShares, withdrawCash c pool mkt, poolBump c pool,
    metaIsWritable wm dex, metaIsWritable wm mkt, metaIsWritable wm dest, metaIsWritable wm vault,
    decide (token = splTokenProgId) || decide (token = splToken2022ProgId)⟩

/-- Computed `WithdrawPlan` corresponding to a valid chain state (both instant and delayed pools). -/
def withdrawPlanOf (c : Chain) (pool receipt dex mkt dest vault token : Pubkey)
    (ix : ByteArray) (wm : List TxAccMeta) : WithdrawPlan :=
  mkWithdrawPlan (withdrawReadOf c pool receipt dex mkt dest vault token ix wm)
    (withdrawCapLimit c pool receipt ix) (withdrawLivePayout c pool mkt ix)

/-- Shared 21-field pre-state base bundle for Op 2 (`Withdraw`), reused by `WithdrawEnabled`
    and `delayed_settlement_of_ledger` without weakening `poolNeRec`, `reqLeShares`, or `delayOk`. -/
structure WithdrawBase (c : Chain) (wm : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (pid pool receipt owner dex mkt dest mint vault token core : Pubkey) : Prop where
  ixLen : ix.size = 9 ∨ 17 ≤ ix.size
  wrPool : metaIsWritable wm pool = true
  wrRec : metaIsWritable wm receipt = true
  ownerSigned : owner ∈ sg
  poolOwner : (c.acctOrEmpty pool).owner = pid
  poolSize : InsPool.size.toNat ≤ (c.acctOrEmpty pool).data.size
  poolMagic : (poolOf c pool).magic = MAGIC_INS_POOL
  poolCore : core = (poolOf c pool).core
  poolDexEq : dex = poolDex c pool
  poolMkt : mkt = (poolOf c pool).market
  poolMintEq : mint = poolMint c pool
  recOwner : (c.acctOrEmpty receipt).owner = pid
  recSize : (c.acctOrEmpty receipt).data.size = InsReceipt.size.toNat
  recMagic : (recOf c receipt).magic = MAGIC_INS_RECPT
  recPool : (recOf c receipt).pool = pool
  recAuth : (recOf c receipt).owner = owner
  reqPos : 0 < ixReq ix
  sharesLeTotal : (recOf c receipt).shares ≤ (poolOf c pool).totalShares
  totalPos : 0 < (poolOf c pool).totalShares
  cooldownOk : 0 < poolCooldown c pool →
    (recOf c receipt).depositSlot.toNat + (poolCooldown c pool).toNat ≤ c.slot.toNat
  minPayoutOk : withdrawMinPayout ix ≤ withdrawPayout c pool receipt mkt ix

/-- Named pre-state enabledness bundle for Op 2 (`Withdraw`), covering both instant (`delay = 0`)
    and delayed (`delay > 0`) pools and both zero-payout and positive-payout runs. -/
structure WithdrawEnabled (c : Chain) (wm : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (pid pool receipt owner dex mkt dest mint vault token core : Pubkey) : Prop
    extends WithdrawBase c wm sg ix pid pool receipt owner dex mkt dest mint vault token core where
  poolNeRec : pool ≠ receipt
  reqLeShares : ixReq ix ≤ (recOf c receipt).shares
  delayOk : 0 < (poolOf c pool).delay →
    0 < (recOf c receipt).pending ∧ ixReq ix ≤ (recOf c receipt).pending ∧
    (recOf c receipt).unlock ≤ c.slot
  posPayoutGates : 0 < withdrawPayout c pool receipt mkt ix →
    metaIsWritable wm dex = true ∧ metaIsWritable wm mkt = true ∧
    metaIsWritable wm dest = true ∧ metaIsWritable wm vault = true ∧
    (token = splTokenProgId ∨ token = splToken2022ProgId)

section WithdrawEval

variable {dex dest mint vault token core : Pubkey} {w : WithdrawShape}

local notation "wm" => withdrawMetas pool receipt owner dex mkt dest mint vault token core w
local notation "wargs" => withdrawInput c pid pool receipt owner dex mkt dest mint vault token core sg ix w

private theorem ofNat_u64_toNat_of_lt {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]

private theorem withdraw_query_eval_iff (S : StrictInput.Prefix 10 c wm sg ix pid) (rd : WithdrawRead) :
    (withdrawQuery (poolOf c pool).kind).eval wargs = .ok rd ↔
      pool ≠ receipt ∧ metaIsWritable wm pool = true ∧ metaIsWritable wm receipt = true ∧ owner ∈ sg ∧
      (c.acctOrEmpty pool).owner = pid ∧ InsPool.size.toNat ≤ (c.acctOrEmpty pool).data.size ∧
      (poolOf c pool).magic = MAGIC_INS_POOL ∧
      core = (poolOf c pool).core ∧ dex = poolDex c pool ∧ mkt = (poolOf c pool).market ∧
      mint = poolMint c pool ∧
      (c.acctOrEmpty receipt).owner = pid ∧ (c.acctOrEmpty receipt).data.size = InsReceipt.size.toNat ∧
      (recOf c receipt).magic = MAGIC_INS_RECPT ∧ (recOf c receipt).pool = pool ∧
      (recOf c receipt).owner = owner ∧ (ix.size = 9 ∨ 17 ≤ ix.size) ∧
      0 < ixReq ix ∧ (recOf c receipt).shares ≤ (poolOf c pool).totalShares ∧
      ixReq ix ≤ (recOf c receipt).shares ∧ 0 < (poolOf c pool).totalShares ∧
      rd = withdrawReadOf c pool receipt dex mkt dest vault token ix wm := by
  have ltPool : (c.acctOrEmpty pool).data.size < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (S.bounds.2.1 ⟨pool, w.pool⟩ (by simp [withdrawMetas]))
  have ltRec : (c.acctOrEmpty receipt).data.size < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (S.bounds.2.1 ⟨receipt, w.receipt⟩ (by simp [withdrawMetas]))
  have ltMkt : (c.acctOrEmpty mkt).data.size < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (S.bounds.2.1 ⟨mkt, w.mkt⟩ (by simp [withdrawMetas]))
  have ltIx : ix.size < 2 ^ 64 := by
    have hb := S.bounds.2.2
    omega
  have hPoolSz : (UInt64.ofNat (c.acctOrEmpty pool).data.size ≥ InsPoolOff.size) ↔
      InsPool.size.toNat ≤ (c.acctOrEmpty pool).data.size := by
    rw [ge_iff_le, UInt64.le_iff_toNat_le, ofNat_u64_toNat_of_lt ltPool]
    rfl
  have hRecSz : (UInt64.ofNat (c.acctOrEmpty receipt).data.size = InsRecOff.size) ↔
      (c.acctOrEmpty receipt).data.size = InsReceipt.size.toNat := by
    constructor
    · intro h
      have := congrArg UInt64.toNat h
      rwa [ofNat_u64_toNat_of_lt ltRec] at this
    · intro h
      apply UInt64.toNat_inj.mp
      rw [ofNat_u64_toNat_of_lt ltRec, h]
      rfl
  have hMktSz : decide (UInt64.ofNat (c.acctOrEmpty mkt).data.size ≥ MktOff.size) =
      decide (Market.size.toNat ≤ (c.acctOrEmpty mkt).data.size) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, ofNat_u64_toNat_of_lt ltMkt]
  have hIx9 : (UInt64.ofNat ix.size == 9) = decide (ix.size = 9) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h
      have := congrArg UInt64.toNat h
      simpa [ofNat_u64_toNat_of_lt ltIx] using this
    · intro h
      rw [h]
      rfl
  have hIxGe17 : decide (UInt64.ofNat ix.size ≥ 17) = decide (17 ≤ ix.size) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, ofNat_u64_toNat_of_lt ltIx]
    rfl
  have hIxValid : ((UInt64.ofNat ix.size == 9) || decide (UInt64.ofNat ix.size ≥ 17)) = true ↔
      (ix.size = 9 ∨ 17 ≤ ix.size) := by
    rw [hIx9, hIxGe17, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  have hMinEval : (Query.branch (l := 9) (decide (UInt64.ofNat ix.size ≥ 17)) (Query.argAt 9)
      (Pure.pure 0)).eval wargs = .ok (withdrawMinPayout ix) := by
    simp only [Query.branch, hIxGe17, withdrawMinPayout]
    by_cases h17 : 17 ≤ ix.size
    · simp only [h17, decide_true, ↓reduceIte]
      rfl
    · simp only [h17, decide_false, Bool.false_eq_true, ↓reduceIte]
      rfl
  have hCashEval (hCore : core = (poolOf c pool).core) :
      (Query.branch (l := 9) (decide ((c.acctOrEmpty mkt).owner = core) &&
          decide (UInt64.ofNat (c.acctOrEmpty mkt).data.size ≥ MktOff.size))
        (Query.branch ((mktOf c mkt).magic == MAGIC_MARKET &&
            (mktOf c mkt).marketId == (poolOf c pool).marketId)
          (Query.word .mkt (poolCashOff (poolOf c pool).kind)) (Pure.pure 0))
        (Pure.pure 0)).eval wargs = .ok (withdrawCash c pool mkt) := by
    rw [hCore, hMktSz]
    have merge {α : Type} (p q : Bool) (y z : α) :
        (if p then (if q then y else z) else z) = if p && q then y else z := by
      cases p
      all_goals rfl
    simp only [Query.branch]
    rw [merge]
    have test : matching c pool mkt =
        ((decide ((c.acctOrEmpty mkt).owner = (poolOf c pool).core) &&
          decide (Market.size.toNat ≤ (c.acctOrEmpty mkt).data.size)) &&
        ((mktOf c mkt).magic == MAGIC_MARKET && (mktOf c mkt).marketId == (poolOf c pool).marketId)) := by
      simp only [matching, Bool.and_assoc]
    rw [← test]
    unfold withdrawCash
    split
    · rfl
    · rfl
  constructor
  · intro hq
    svm_query_ok [withdrawQuery, queryIsTokenProg] at hq
    obtain ⟨ne, wrP, wrR, auth, ⟨ownP, szP, magP⟩, hCore, hDex, hMkt, hMint,
      ownR, szR, magR, hRPool, hROwn, hIxOk, mp, hMp, hBurnPos, hShLe, hBurnLe, hTotPos, cash, hCash, hEq⟩ := hq
    have ne' : pool ≠ receipt :=
      fun h => Bool.noConfusion ((congrArg (!·) (decide_eq_true h)).symm.trans ne)
    have hCore' : core = (poolOf c pool).core := of_decide_eq_true hCore
    have hMpEq : mp = withdrawMinPayout ix := Except.ok.inj (hMp.symm.trans hMinEval)
    have hCashEq : cash = withdrawCash c pool mkt := Except.ok.inj (hCash.symm.trans (hCashEval hCore'))
    refine ⟨ne', wrP, wrR, of_decide_eq_true auth, of_decide_eq_true ownP, hPoolSz.mp szP, magP,
      hCore', of_decide_eq_true hDex, of_decide_eq_true hMkt, of_decide_eq_true hMint,
      of_decide_eq_true ownR, hRecSz.mp szR, magR, of_decide_eq_true hRPool, of_decide_eq_true hROwn,
      hIxValid.mp hIxOk, hBurnPos, hShLe, hBurnLe, hTotPos, ?_⟩
    rw [← hEq, hMpEq, hCashEq]
    rfl
  · rintro ⟨ne, wrP, wrR, auth, ownP, szP, magP, hCore, hDex, hMkt, hMint,
      ownR, szR, magR, hRPool, hROwn, hIxOk, hBurnPos, hShLe, hBurnLe, hTotPos, rfl⟩
    svm_query_ok [withdrawQuery, queryIsTokenProg]
    have ne' : (!decide (pool = receipt)) = true := congrArg (!·) (decide_eq_false ne)
    exact ⟨ne', wrP, wrR, decide_eq_true auth, ⟨decide_eq_true ownP, hPoolSz.mpr szP, magP⟩,
      decide_eq_true hCore, decide_eq_true hDex, decide_eq_true hMkt, decide_eq_true hMint,
      decide_eq_true ownR, hRecSz.mpr szR, magR, decide_eq_true hRPool, decide_eq_true hROwn,
      hIxValid.mpr hIxOk, withdrawMinPayout ix, hMinEval, hBurnPos, hShLe, hBurnLe, hTotPos,
      withdrawCash c pool mkt, hCashEval hCore, rfl⟩

private theorem withdraw_compute_eval_iff {rd : WithdrawRead} (hTot : 0 < rd.totSh)
    (hLe : rd.burn ≤ rd.totSh) (plan : WithdrawPlan) :
    (withdrawCompute rd c.slot).eval = .ok plan ↔
      (0 < rd.cd → rd.depSlot.toNat + rd.cd.toNat ≤ c.slot.toNat) ∧
      (0 < rd.delay → 0 < rd.pendingSh ∧ rd.burn ≤ rd.pendingSh ∧ rd.unlockSlot ≤ c.slot) ∧
      let cap := if rd.delay > 0 then
        UInt64.ofNat (floorMulDiv rd.burn.toNat rd.exitCap.toNat rd.pendingSh.toNat)
        else 0xFFFFFFFFFFFFFFFF
      let live := UInt64.ofNat (floorMulDiv rd.burn.toNat rd.ins.toNat rd.totSh.toNat)
      let p := mkWithdrawPlan rd cap live
      rd.minPayout ≤ p.payout ∧
      (0 < p.payout → rd.wDex = true ∧ rd.wMkt = true ∧ rd.wDest = true ∧ rd.wVault = true ∧ rd.tokOk = true) ∧
      plan = p := by
  have hTotNe : rd.totSh ≠ 0 := (UInt64.ne_of_lt hTot).symm
  have hLiveFit : rd.burn.toNat * rd.ins.toNat / rd.totSh.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (floorMulDiv_le_right _ _ _ (UInt64.le_iff_toNat_le.mp hLe)) rd.ins.toNat_lt
  have hLiveOk : (Query.Scalar.mulDiv rd.burn rd.ins rd.totSh).eval =
      .ok (UInt64.ofNat (floorMulDiv rd.burn.toNat rd.ins.toNat rd.totSh.toNat)) := by
    simp only [Query.Scalar.mulDiv, hTotNe, hLiveFit, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
    rfl
  have hCdIff : (Query.Scalar.when (decide (rd.cd > 0)) (do
        let cdUnlock ← Query.Scalar.add rd.depSlot rd.cd
        Query.Scalar.require (decide (c.slot ≥ cdUnlock)) IErr.cooldownActive)).eval = .ok () ↔
      (0 < rd.cd → rd.depSlot.toNat + rd.cd.toNat ≤ c.slot.toNat) := by
    rw [Query.Scalar.eval_ok_when]
    simp only [decide_eq_true_eq, gt_iff_lt, Query.Scalar.eval_ok_bind, Query.Scalar.eval_ok_require]
    constructor
    · intro h hcd
      obtain ⟨u, hAdd, hGe⟩ := h hcd
      dsimp only [Query.Scalar.add] at hAdd
      split at hAdd
      · rename_i hlt
        cases hAdd
        have hle := UInt64.le_iff_toNat_le.mp hGe
        rwa [u64_add_toNat_noWrap hlt] at hle
      · cases hAdd
    · intro h hcd
      have hle := h hcd
      have hlt : rd.depSlot.toNat + rd.cd.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt hle c.slot.toNat_lt
      refine ⟨rd.depSlot + rd.cd, ?_, UInt64.le_iff_toNat_le.mpr (by rwa [u64_add_toNat_noWrap hlt])⟩
      simp only [Query.Scalar.add, hlt, ↓reduceIte]
  have hCapIff (cap : UInt64) : (Query.Scalar.ite (decide (rd.delay > 0)) (do
        Query.Scalar.require (decide (rd.pendingSh > 0)) IErr.withdrawNotRequested
        Query.Scalar.require (decide (rd.burn ≤ rd.pendingSh)) IErr.withdrawExceedsRequest
        Query.Scalar.require (decide (c.slot ≥ rd.unlockSlot)) IErr.withdrawTimerActive
        Query.Scalar.mulDiv rd.burn rd.exitCap rd.pendingSh)
        (Pure.pure 0xFFFFFFFFFFFFFFFF)).eval = .ok cap ↔
      (0 < rd.delay → 0 < rd.pendingSh ∧ rd.burn ≤ rd.pendingSh ∧ rd.unlockSlot ≤ c.slot) ∧
      cap = (if rd.delay > 0 then
        UInt64.ofNat (floorMulDiv rd.burn.toNat rd.exitCap.toNat rd.pendingSh.toNat)
        else 0xFFFFFFFFFFFFFFFF) := by
    rw [Query.Scalar.eval_ok_ite]
    simp only [Query.Scalar.eval_ok_bind, Query.Scalar.eval_ok_require, Query.Scalar.eval_ok_pure,
      Query.exists_unit, decide_eq_true_eq, decide_eq_false_iff_not, gt_iff_lt]
    by_cases hd : 0 < rd.delay
    · simp only [hd, true_and, not_true_eq_false, false_and, or_false, true_imp_iff, ↓reduceIte]
      have mkCap (hp : 0 < rd.pendingSh) (hb : rd.burn ≤ rd.pendingSh) :
          (Query.Scalar.mulDiv rd.burn rd.exitCap rd.pendingSh).eval =
            .ok (UInt64.ofNat (floorMulDiv rd.burn.toNat rd.exitCap.toNat rd.pendingSh.toNat)) := by
        have hpNe : rd.pendingSh ≠ 0 := (UInt64.ne_of_lt hp).symm
        have hFit : rd.burn.toNat * rd.exitCap.toNat / rd.pendingSh.toNat < 2 ^ 64 :=
          Nat.lt_of_le_of_lt (floorMulDiv_le_right _ _ _ (UInt64.le_iff_toNat_le.mp hb)) rd.exitCap.toNat_lt
        simp only [Query.Scalar.mulDiv, hpNe, hFit, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        rfl
      constructor
      · rintro ⟨hp, hb, hu, hMd⟩
        rw [mkCap hp hb, Except.ok.injEq] at hMd
        exact ⟨⟨hp, hb, hu⟩, hMd.symm⟩
      · rintro ⟨⟨hp, hb, hu⟩, rfl⟩
        exact ⟨hp, hb, hu, mkCap hp hb⟩
    · simp only [hd, false_and, not_false_eq_true, true_and, false_or, false_imp_iff, ↓reduceIte, eq_comm]
  unfold withdrawCompute withdrawComputeSpec
  simp only [Query.Scalar.eval_ok_bind, Query.Scalar.eval_ok_when, Query.Scalar.eval_ok_require,
    Query.Scalar.eval_ok_pure, Query.exists_unit, hCdIff, hCapIff, hLiveOk, Except.ok.injEq,
    exists_eq_left', decide_eq_true_eq, gt_iff_lt]
  constructor
  · rintro ⟨hCd, cap, ⟨hDel, rfl⟩, hMin, hPos, rfl⟩
    exact ⟨hCd, hDel, hMin, hPos, rfl⟩
  · rintro ⟨hCd, hDel, hMin, hPos, rfl⟩
    exact ⟨hCd, _, ⟨hDel, rfl⟩, hMin, hPos, rfl⟩

/-- Exact evaluation characterization of Op 2 (`Withdraw`) covering both instant (`delay = 0`)
    and delayed (`delay > 0`) pools, and both zero-payout (reaped/empty market) and positive-payout runs. -/
theorem withdraw_eval_ok_iff (S : StrictInput.Prefix 10 c wm sg ix pid)
    (r : WithdrawRead × WithdrawPlan × Contract.Words × Contract.Words) :
    (withdrawAction (poolOf c pool).kind).eval wargs c.slot = .ok r ↔
      WithdrawEnabled c wm sg ix pid pool receipt owner dex mkt dest mint vault token core ∧
      r = (withdrawReadOf c pool receipt dex mkt dest vault token ix wm,
           withdrawPlanOf c pool receipt dex mkt dest vault token ix wm,
           (withdrawPoolWrites (withdrawReadOf c pool receipt dex mkt dest vault token ix wm) c.slot
             (withdrawPlanOf c pool receipt dex mkt dest vault token ix wm)).words,
           (withdrawReceiptWrites (withdrawReadOf c pool receipt dex mkt dest vault token ix wm) c.slot
             (withdrawPlanOf c pool receipt dex mkt dest vault token ix wm)).words) := by
  obtain ⟨rd, plan, fs₁, fs₂⟩ := r
  rw [Query.CpiUpdate2.eval_ok]
  constructor
  · rintro ⟨_, hQ, hC, hF1, hF2⟩
    obtain ⟨ne, wrP, wrR, auth, ownP, szP, magP, hCore, hDex, hMkt, hMint,
      ownR, szR, magR, hRPool, hROwn, hIxOk, hBurnPos, hShLe, hBurnLe, hTotPos, rfl⟩ :=
      (withdraw_query_eval_iff S rd).mp hQ
    obtain ⟨hCd, hDel, hMin, hPos, rfl⟩ :=
      (withdraw_compute_eval_iff (c := c) hTotPos (UInt64.le_trans hBurnLe hShLe) plan).mp hC
    refine ⟨⟨⟨hIxOk, wrP, wrR, auth, ownP, szP, magP, hCore, hDex, hMkt, hMint,
      ownR, szR, magR, hRPool, hROwn, hBurnPos, hShLe, hTotPos, hCd, hMin⟩,
      ne, hBurnLe, hDel, ?_⟩, ?_⟩
    · intro hPay
      obtain ⟨wD, wM, wDst, wV, hTok⟩ := hPos hPay
      refine ⟨wD, wM, wDst, wV, ?_⟩
      simpa only [withdrawReadOf, Bool.or_eq_true, decide_eq_true_eq] using hTok
    · rw [← hF1, ← hF2]
      rfl
  · rintro ⟨en, hEq⟩
    cases hEq
    refine ⟨en.ixLen.elim (fun h => h ▸ Nat.le_refl 9) (fun h => Nat.le_trans (by decide) h),
      (withdraw_query_eval_iff S _).mpr ⟨en.poolNeRec, en.wrPool, en.wrRec, en.ownerSigned,
        en.poolOwner, en.poolSize, en.poolMagic, en.poolCore, en.poolDexEq, en.poolMkt, en.poolMintEq,
        en.recOwner, en.recSize, en.recMagic, en.recPool, en.recAuth, en.ixLen, en.reqPos, en.sharesLeTotal,
        en.reqLeShares, en.totalPos, rfl⟩,
      (withdraw_compute_eval_iff (c := c) en.totalPos (UInt64.le_trans en.reqLeShares en.sharesLeTotal) _).mpr
        ⟨en.cooldownOk, en.delayOk, en.minPayoutOk, fun hPay => ?_, rfl⟩, rfl, rfl⟩
    obtain ⟨wD, wM, wDst, wV, hTok⟩ := en.posPayoutGates hPay
    refine ⟨wD, wM, wDst, wV, ?_⟩
    simpa only [withdrawReadOf, Bool.or_eq_true, decide_eq_true_eq] using hTok

/-- Unfolded enabledness characterization for Op 2 (`Withdraw`), matching `close_enabled` and covering
    both instant (`delay = 0`, no queued request needed) and delayed (`delay > 0`) pools. -/
theorem withdraw_enabled (S : StrictInput.Prefix 10 c wm sg ix pid) :
    (withdrawLocalContract c pid pool receipt owner dex mkt dest mint vault token core sg ix w).Enabled
      (fun _ _ => False) ⟨pid, wm, sg⟩ c.acctOrEmpty ↔
      WithdrawEnabled c wm sg ix pid pool receipt owner dex mkt dest mint vault token core := by
  refine (Query.CpiUpdate2.localModel_enabled (withdrawAction (poolOf c pool).kind)
    (withdraw_layout _) (c := c) (ms := wm) (sg := sg) (ix := ix) (pid := pid) (withdrawIndex w) c.slot).trans ?_
  constructor
  · rintro ⟨r, h⟩
    exact ((withdraw_eval_ok_iff S r).mp h).1
  · intro h
    exact ⟨_, (withdraw_eval_ok_iff S _).mpr ⟨h, rfl⟩⟩

end WithdrawEval

end Withdraw

end Percolator.Verify.PromiseInsBufDelayedExitFwd
#eval LeanSVM.Verify.Hygiene.auditCurrentModule "Percolator.Verify.PromiseInsBufDelayedExitFwd."
