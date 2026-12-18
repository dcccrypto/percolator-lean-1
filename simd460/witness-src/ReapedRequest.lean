import Percolator.Verify.InsuranceContract
/-! Witness (toly-hunt-1218e): the model contract `requestContract` (d46f3a6b, validated through lean-svm
`Query.Update.verify`) predicts that `RequestWithdraw` COMMITS with `exitCapPayout = 0` when the pool's market
account is empty (closed by Core op 19, lamports 0, reaped). On Agave mainnet (SIMD-0460 + direct mapping) the
compiled program fails with `AccountDataTooSmall` on that input (evidence/simd460-repro.log). -/
namespace HuntWitness
open LeanSVM LeanSVM.Verify HandlerContract Percolator.InsuranceModule MathSpecs
open Percolator.Verify.PromiseInsBufDelayedExitFwd Percolator.Verify.PromiseDelayedExitFwdKit
open scoped LeanSVM.Verify.Query

/-- `RequestReady` with every market field replaced by "the market account is empty". -/
structure ReapedReady (c : Chain) (pid pool receipt owner mkt : Pubkey) (ix : ByteArray) : Prop where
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
  reaped : (c.acctOrEmpty mkt).data.size = 0
  slotFit : c.slot.toNat + (poolOf c pool).delay.toNat < 2 ^ 64

variable {pid receipt owner pool mkt : Pubkey} {c : Chain} {sg : List Pubkey} {ix : ByteArray}

local notation "act" => requestAction (InsPool.kind (poolOf c pool))
local notation "args" => requestInput c pid pool receipt owner mkt sg ix
local notation "rm" => requestMetas pool receipt owner mkt

theorem reaped_request_commits (S : ConstructiveChainAuto.LocalTxSetup c rm sg ix pid)
    (R : ReapedReady c pid pool receipt owner mkt ix) (auth : owner ∈ sg) (idle : (recOf c receipt).pending = 0) :
    (act).eval args c.slot = .ok (queueFields (ixReq ix) c.slot (c.slot + (poolOf c pool).delay) 0) := by
  have wide {k : Pubkey} {amt : UInt64} (mem : (⟨k, false⟩ : TxAccMeta) ∈ rm)
      (size : amt.toNat ≤ (c.acctOrEmpty k).data.size) : UInt64.ofNat (c.acctOrEmpty k).data.size ≥ amt := by
    apply UInt64.le_iff_toNat_le.mpr
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (S.sizes _ mem) (by decide))]
    exact size
  refine (Query.Update.eval_ok ..).mpr ⟨R.len, (ixReq ix, (poolOf c pool).delay, 0), ?_, _, ?_, rfl⟩
  · svm_query_ok [requestAction, quote]
    refine ⟨?_, decide_eq_true auth, ⟨decide_eq_true R.poolOwn, wide (k := pool) (by simp [requestMetas]) R.poolSize,
      R.poolMagic⟩,
      decide_eq_true R.recOwn, ?_, R.recMagic, decide_eq_true R.bound, decide_eq_true R.mine, R.pos, R.delay,
      decide_eq_true R.market.symm, R.total, R.le, idle,
      0, ?_, 0, ?_, rfl⟩
    · simp [requestInput, Query.inputs, requestIndex, metaIsWritable, requestMetas]
    · change UInt64.ofNat (c.acctOrEmpty receipt).data.size = _
      rw [R.recSize]
      rfl
    · simp only [Query.branch]
      have e : ((requestInput c pid pool receipt owner mkt sg ix).acct Pos.mkt).data.size = 0 := R.reaped
      rw [if_neg]
      · rfl
      have small : decide (UInt64.ofNat 0 ≥ Percolator.MktOff.size) = false := by decide
      rw [e, small]
      simp
    · simp only [Query.mulDiv, Query.Scalar.query, Query.Scalar.mulDiv, Query.succeeds_test]
      refine ⟨⟨fun h => absurd (h ▸ R.total : (0 : UInt64) < 0) (by decide), ?_⟩, ?_⟩
      · simp
      · simp
  simp only [requestAction, Query.Scalar.add, Query.succeeds_test]
  exact ⟨R.slotFit, trivial⟩

/-- The validated model contract is ENABLED (the transaction commits the request with cap 0) on a reaped market. -/
theorem reaped_request_enabled (S : ConstructiveChainAuto.LocalTxSetup c rm sg ix pid)
    (R : ReapedReady c pid pool receipt owner mkt ix) (auth : owner ∈ sg) (idle : (recOf c receipt).pending = 0) :
    (requestContract c pid pool receipt owner mkt sg ix).Enabled (fun _ _ => False) ⟨pid, rm, sg⟩ c.acctOrEmpty :=
  (Query.Update.enabled (act) (request_layout _) (c := c) (ms := rm) (sg := sg) (ix := ix) (pid := pid)
    requestIndex).mpr ⟨_, reaped_request_commits S R auth idle⟩

end HuntWitness
#print axioms HuntWitness.reaped_request_commits
#print axioms HuntWitness.reaped_request_enabled
