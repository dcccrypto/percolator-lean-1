import Percolator.Verify.InsuranceContract

/-! Lean witness (std axioms only) for `InsuranceModule` Op 4 `RequestWithdraw` `checkedAdd64`
    overflow DoS on `mkt.insurance + mkt.insFronted` (missing Core's `#56 #15` saturation fix).

    Proves:
    1. **Universal theorem (`requestAction_overflows_of_nav_ge`)**: On ANY chain with a valid
       matching `kind = 0` insurance pool, live receipt, signed owner, writable receipt,
       `pending = 0`, and `mkt.insurance.toNat + mkt.insFronted.toNat ≥ 2^64`,
       `requestAction 0` rejects with `Err.arithmeticOverflow` and `requestContract` is DISABLED.
    2. **Concrete non-vacuous witness (`concrete_overflow_witness`)**: Instantiates the universal
       theorem on a concrete `Chain` where `mkt.insurance = 2^64 - 2_000_000` (fits in `u64`),
       `mkt.insFronted = 10_000_000`, and every other `RequestReady` precondition holds —
       proving `RequestReady` is falsified and `requestContract` is disabled. -/
namespace InsNavOverflowWitness

open LeanSVM LeanSVM.Verify HandlerContract Percolator Percolator.InsuranceModule
open Percolator.Verify.PromiseInsBufDelayedExitFwd
open Percolator.Verify.PromiseDelayedExitFwdKit
open scoped LeanSVM.Verify.Query

/-- **Universal overflow rejection**: whenever `mkt.insurance + mkt.insFronted ≥ 2^64` on a live
    matching `kind = 0` insurance pool, `navQuote 0` rejects with `Err.arithmeticOverflow`,
    so `requestAction 0` rejects and `requestContract` is disabled (blocking delayed-exit LPs). -/
theorem navQuote_overflow {c : Chain} {pid pool receipt owner mkt : Pubkey} {sg : List Pubkey}
    {ix : ByteArray} {q : QueueShape}
    (hOv : 2 ^ 64 ≤ (mktOf c mkt).insurance.toNat + (mktOf c mkt).insFronted.toNat) :
    (navQuote 0).eval (requestInput c pid pool receipt owner mkt sg ix q) =
      .error Err.arithmeticOverflow := by
  have hNotLt : ¬ ((mktOf c mkt).insurance.toNat + (mktOf c mkt).insFronted.toNat < 2 ^ 64) :=
    Nat.not_lt.mpr hOv
  unfold navQuote
  simp only [Query.branch, beq_self_eq_true, ↓reduceIte, Query.bind, Bind.bind, Except.bind,
    Query.word, Query.add, Query.Scalar.query, Query.Scalar.add]
  change (if (mktOf c mkt).insurance.toNat + (mktOf c mkt).insFronted.toNat < 2 ^ 64 then _ else _) = _
  rw [ite_eq_right hNotLt]

theorem requestContract_disabled_of_overflow {c : Chain} {pid pool receipt owner mkt : Pubkey}
    {sg : List Pubkey} {ix : ByteArray} {q : QueueShape}
    (hKind : (poolOf c pool).kind = 0)
    (hMatch : matching c pool mkt = true)
    (hMktLt : (c.acctOrEmpty mkt).data.size < 2 ^ 64)
    (hOv : 2 ^ 64 ≤ (mktOf c mkt).insurance.toNat + (mktOf c mkt).insFronted.toNat) :
    ¬ (requestContract c pid pool receipt owner mkt sg ix q).Enabled (fun _ _ => False)
        ⟨pid, requestMetas pool receipt owner mkt q, sg⟩ c.acctOrEmpty := by
  unfold requestContract
  rw [hKind]
  have hEn := Query.Update.enabled (requestAction 0) (request_layout 0)
    (c := c) (ms := requestMetas pool receipt owner mkt q)
    (sg := sg) (ix := ix) (pid := pid) (requestIndex q)
  dsimp only at hEn
  rw [hEn]
  rintro ⟨fs, hOk⟩
  obtain ⟨_, _, hRead, _⟩ := (Query.Update.eval_ok ..).mp hOk
  svm_query_ok [requestAction, quote] at hRead
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, nav, hNav, _⟩ := hRead
  have hSzGe : decide (UInt64.ofNat (c.acctOrEmpty mkt).data.size ≥ MktOff.size) =
      decide (Market.size.toNat ≤ (c.acctOrEmpty mkt).data.size) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt hMktLt]
  unfold matching at hMatch
  simp only [Bool.and_eq_true] at hMatch
  obtain ⟨⟨⟨hOwn, hSz⟩, hMag⟩, hMid⟩ := hMatch
  have hHdr : (decide ((c.acctOrEmpty mkt).owner = (poolOf c pool).core) &&
      decide (UInt64.ofNat (c.acctOrEmpty mkt).data.size ≥ MktOff.size)) = true := by
    rw [Bool.and_eq_true, hSzGe]
    exact ⟨hOwn, hSz⟩
  have hFlds : ((mktOf c mkt).magic == MAGIC_MARKET &&
      (mktOf c mkt).marketId == (poolOf c pool).marketId) = true := by
    rw [Bool.and_eq_true]
    exact ⟨hMag, hMid⟩
  simp only [Query.branch] at hNav
  change (if (decide ((c.acctOrEmpty mkt).owner = (poolOf c pool).core) &&
      decide (UInt64.ofNat (c.acctOrEmpty mkt).data.size ≥ MktOff.size)) = true then
        if ((mktOf c mkt).magic == MAGIC_MARKET &&
            (mktOf c mkt).marketId == (poolOf c pool).marketId) = true then
          (navQuote 0).eval (requestInput c pid pool receipt owner mkt sg ix q)
        else Except.ok 0
      else Except.ok 0) = Except.ok nav at hNav
  rw [hHdr, ite_eq_left rfl, hFlds, ite_eq_left rfl, navQuote_overflow hOv] at hNav
  cases hNav

/-! ### Concrete Non-Vacuous Witness -/

private abbrev pk (n : UInt64) : Pubkey := ⟨n, 0, 0, 0⟩
private def insProg  : Pubkey := pk 1
private def coreProg : Pubkey := pk 2
private def poolKey  : Pubkey := pk 10
private def recKey   : Pubkey := pk 11
private def ownerKey : Pubkey := pk 12
private def mktKey   : Pubkey := pk 13

private def zeroBytes (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩
private def putU32 (b : ByteArray) (off : UInt64) (v : UInt32) : ByteArray :=
  patch b off.toNat [v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8]
private def putU64 (b : ByteArray) (off : UInt64) (v : UInt64) : ByteArray :=
  patch b off.toNat (u64ToLeBytes v)
private def putPk (b : ByteArray) (off : UInt64) (k : Pubkey) : ByteArray :=
  patch b off.toNat (pubkeyToBytes k)

private def poolData : ByteArray :=
  let b := zeroBytes InsPoolOff.size.toNat
  let b := putU32 b InsPoolOff.magic MAGIC_INS_POOL
  let b := putU64 b InsPoolOff.totalShares 2_000
  let b := putPk  b InsPoolOff.percolatorProg coreProg
  let b := putPk  b InsPoolOff.market mktKey
  let b := putU64 b InsPoolOff.withdrawDelaySlots 10
  let b := putU64 b InsPoolOff.marketId 7
  b

private def recData : ByteArray :=
  let b := zeroBytes InsRecOff.size.toNat
  let b := putU32 b InsRecOff.magic MAGIC_INS_RECPT
  let b := putU64 b InsRecOff.shares 1_000
  let b := putPk  b InsRecOff.pool poolKey
  let b := putPk  b InsRecOff.owner ownerKey
  b

private def insCash : UInt64 := 0xFFFFFFFFFFFFFFFF - 2_000_000
private def frontedAmt : UInt64 := 10_000_000

private def mktData : ByteArray :=
  let b := zeroBytes MktOff.size.toNat
  let b := putU32 b MktOff.magic MAGIC_MARKET
  let b := putU64 b MktOff.insurance insCash
  let b := putU64 b MktOff.insFronted frontedAmt
  let b := putU64 b MktOff.marketId 7
  b

private def poolAcct  : ChainAcct := ⟨poolKey,  insProg,  2_060_160, poolData, false⟩
private def recAcct   : ChainAcct := ⟨recKey,   insProg,  2_000_000, recData,  false⟩
private def ownerAcct : ChainAcct := ⟨ownerKey, pk 0,     1_000_000, zeroBytes 0, false⟩
private def mktAcct   : ChainAcct := ⟨mktKey,   coreProg, 5_000_000, mktData,  false⟩

private def accts (k : Pubkey) : Option ChainAcct :=
  if k = poolKey then some poolAcct
  else if k = recKey then some recAcct
  else if k = ownerKey then some ownerAcct
  else if k = mktKey then some mktAcct
  else none

private def chain : Chain where
  accts := accts
  slot := 500
  keysConsistent := by
    intro k a h
    unfold accts at h
    split at h
    · cases h; exact (‹k = poolKey›).symm
    · split at h
      · cases h; exact (‹k = recKey›).symm
      · split at h
        · cases h; exact (‹k = ownerKey›).symm
        · split at h
          · cases h; exact (‹k = mktKey›).symm
          · cases h

private def reqIx : ByteArray := ⟨([4] ++ u64ToLeBytes 500).toArray⟩

theorem concrete_facts :
    matching chain poolKey mktKey = true ∧
    (poolOf chain poolKey).kind = 0 ∧
    (chain.acctOrEmpty mktKey).data.size < 2 ^ 64 ∧
    2 ^ 64 ≤ (mktOf chain mktKey).insurance.toNat + (mktOf chain mktKey).insFronted.toNat := by
  decide +kernel

theorem concrete_requestReady_falsified :
    ¬ RequestReady chain insProg poolKey recKey ownerKey mktKey reqIx := by
  intro R
  have hFit := R.navFit concrete_facts.1 concrete_facts.2.1
  have hOv := concrete_facts.2.2.2
  omega

theorem concrete_navQuote_overflows :
    (navQuote 0).eval (requestInput chain insProg poolKey recKey ownerKey mktKey [ownerKey] reqIx {}) =
      .error Err.arithmeticOverflow :=
  navQuote_overflow concrete_facts.2.2.2

theorem concrete_requestContract_disabled :
    ¬ (requestContract chain insProg poolKey recKey ownerKey mktKey [ownerKey] reqIx {}).Enabled
      (fun _ _ => False) ⟨insProg, requestMetas poolKey recKey ownerKey mktKey {}, [ownerKey]⟩
      chain.acctOrEmpty :=
  requestContract_disabled_of_overflow concrete_facts.2.1 concrete_facts.1
    concrete_facts.2.2.1 concrete_facts.2.2.2

#print axioms navQuote_overflow
#print axioms requestContract_disabled_of_overflow
#print axioms concrete_requestReady_falsified
#print axioms concrete_navQuote_overflows
#print axioms concrete_requestContract_disabled

end InsNavOverflowWitness
