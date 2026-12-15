/-
  toly-newproofs2 W1 (residual of #181), percolator-lean 2608670.
  Fixture defs copied verbatim from Percolator/Verify/AbstractVaultCancelUnlockedGuard.lean:134-228
  (private there); only change: `slot` is a parameter (`depPreStateAt`, `op8StateAt`).
  Toly's own witness uses slot 10 = exitUnlockSlot. Here slot 9 = exitUnlockSlot - 1.
-/
import Percolator.Verify.AbstractVaultCancelUnlockedGuard

open LeanSVM LeanSVM.AccountView LeanSVM.Verify LeanSVM.Verify.SymExec
open Percolator Percolator.PercolatorVault Percolator.OracleAmmMatcher Percolator.Verify.TypedVaultAmmExit

namespace TolyNewproofs2.W1

private def slotStride (dlen : UInt64) : UInt64 := (dlen + ABI.accStrideRoundAdd) &&& ABI.align8Mask
private inductive WordTree where | empty | node (off : Nat) (val : UInt64) (lo hi : WordTree)
private def WordTree.lookup : WordTree → Nat → UInt64
  | .empty, _ => 0
  | .node off val lo hi, a => if a < off then lo.lookup a else if a = off then val else hi.lookup a
private def WordTree.insert : WordTree → Nat → UInt64 → WordTree
  | .empty, a, v => .node a v .empty .empty
  | .node off val lo hi, a, v =>
    if a < off then .node off val (lo.insert a v) hi
    else if a = off then .node off v lo hi else .node off val lo (hi.insert a v)
private def treeMem (t : WordTree) (addr : Ptr) : UInt8 :=
  if addr.toNat < ACC_MEM_LO.toNat then 0
  else LeanSVM.Verify.u64Byte (t.lookup ((addr.toNat - ACC_MEM_LO.toNat) / 8)) ((addr.toNat - ACC_MEM_LO.toNat) % 8)
private def tPut64 (t : WordTree) (p v : UInt64) : WordTree := t.insert ((p.toNat - ACC_MEM_LO.toNat) / 8) v
private def tPutPub (t : WordTree) (p : Ptr) (k : LeanSVM.Verify.Pubkey) : WordTree :=
  tPut64 (tPut64 (tPut64 (tPut64 t p k.w0) (p + 8) k.w1) (p + 16) k.w2) (p + 24) k.w3
private def tPutHdr (t : WordTree) (slot : Ptr) (wr sg : UInt8)
    (key own : LeanSVM.Verify.Pubkey) (dlen : UInt64) : WordTree :=
  let w0 := ABI.nonDupMarker.toUInt64 ||| (sg.toUInt64 <<< 8) ||| (wr.toUInt64 <<< 16)
  tPut64 (tPutPub (tPutPub (tPut64 t slot w0) (slot + 8) key) (slot + 40) own) (slot + 80) dlen
private def tPutList (t : WordTree) (ps : List (Ptr × UInt64)) : WordTree :=
  ps.foldl (fun acc kv => tPut64 acc kv.1 kv.2) t
private def pk (n : UInt64) : LeanSVM.Verify.Pubkey := ⟨n, 0, 0, 0⟩
private def kAuth : LeanSVM.Verify.Pubkey :=
  ⟨13172416110784217661, 17147057411228562355, 16368728175085738031, 4405839489221343403⟩
private def accPtrs (p : Ptr) : List UInt64 → List Ptr
  | [] => [] | d :: ds => p :: accPtrs (p + slotStride d) ds
private def ds : List Ptr :=
  accPtrs (ACC_MEM_LO + 8) [PvOff.size, PvRecOff.size, 0, 165, 160, PflOff.size, 82, 165, 0, 0]
private def os : List Ptr := accPtrs (ACC_MEM_LO + 8) [PvOff.size, PflOff.size, 0, 0, AmmOff.size]
private def putVaultAndPfl (t : WordTree) (sV sP : Ptr) (wr : UInt8)
    (totSh pend cap lockMm : UInt64) : WordTree :=
  let dV := sV + 88
  let mw := MAGIC_PVAULT.toUInt64 ||| ((254 : UInt64) <<< 32) ||| ((1 : UInt64) <<< 40)
  let t := tPutPub (tPutPub (tPutPub (tPutHdr t sV wr 0 (pk 401) (pk 404) PvOff.size)
    (dV + PvOff.percProg) (pk 409)) (dV + PvOff.dex) (pk 411)) (dV + PvOff.vaultPortfolio) (pk 405)
  let t := tPutList (tPutPub t (dV + PvOff.allowedMatcherProg) (pk 420))
    [(dV + PvOff.magic, mw), (dV + PvOff.totalShares, totSh), (dV + PvOff.totalPendingShares, pend)]
  let dP := sP + 88
  let t := tPutPub (tPutPub (tPutHdr t sP wr 0 (pk 405) (pk 409) PflOff.size)
    (dP + PflOff.dex) (pk 411)) (dP + PflOff.owner) kAuth
  tPutList t [(dP + PflOff.magic, MAGIC_PORTFOLIO.toUInt64), (dP + PflOff.capital, cap),
    (dP + PflOff.totalLockedMm, lockMm)]
private def depTree : WordTree :=
  let dix := ds[9]! + slotStride 0
  let t := putVaultAndPfl (tPut64 .empty ACC_MEM_LO 10) ds[0]! ds[5]! 1 1000 600 1000 1000
  let d1 := ds[1]! + 88
  let t := tPutPub (tPutPub (tPutHdr t ds[1]! 1 0 (pk 402) (pk 404) PvRecOff.size)
    (d1 + PvRecOff.vault) (pk 401)) (d1 + PvRecOff.owner) (pk 403)
  let t := tPutPub (tPutPub (tPutHdr (tPutHdr t ds[2]! 0 1 (pk 403) (pk 404) 0)
    ds[3]! 1 0 (pk 415) LeanSVM.Verify.splTokenProgId 165) (ds[3]! + 88) (pk 413)) (ds[3]! + 120) (pk 403)
  let t := tPutHdr (tPutHdr (tPutHdr (tPutHdr (tPutHdr t ds[4]! 1 0 (pk 411) (pk 409) 160)
    ds[6]! 0 0 (pk 413) LeanSVM.Verify.splTokenProgId 82) ds[7]! 1 0 (pk 414) LeanSVM.Verify.splTokenProgId 165)
    ds[8]! 0 0 LeanSVM.Verify.splTokenProgId (pk 404) 0) ds[9]! 0 0 (pk 409) (pk 404) 0
  tPutList (tPutPub t (dix + 32) (pk 404)) [(d1 + PvRecOff.magic, MAGIC_PVREC.toUInt64),
    (d1 + PvRecOff.shares, 400), (ds[3]! + 152, 5000), (dix, 24),
    (dix + 8, (2 : UInt64) ||| ((1000 : UInt64) <<< 8)), (dix + 16, (1000 : UInt64) >>> 56)]
private def op8Tree (totSh pend cap lockMm : UInt64) : WordTree :=
  let ix := os[4]! + slotStride AmmOff.size
  let t := putVaultAndPfl (tPut64 .empty ACC_MEM_LO 5) os[0]! os[1]! 0 totSh pend cap lockMm
  let t := tPutHdr (tPutHdr (tPutHdr t os[2]! 0 0 kAuth (pk 404) 0) os[3]! 0 0 (pk 420) (pk 404) 0)
    os[4]! 1 0 (pk 421) (pk 420) AmmOff.size
  let d4 := os[4]! + 88
  let t := tPutPub (tPutPub (tPutPub t (d4 + AmmOff.lpPfl) (pk 405)) (d4 + AmmOff.dex) (pk 411))
    (d4 + AmmOff.percolatorProg) (pk 409)
  tPutList (tPutPub t (ix + 16) (pk 404)) [(d4 + AmmOff.magic, MAGIC_MRET.toUInt64),
    (d4 + AmmOff.cooldownSlots, 5), (d4 + AmmOff.startSlot, 1), (d4 + AmmOff.exitRequestSlot, 5),
    (d4 + AmmOff.exitUnlockSlot, 10), (ix, 8), (ix + 8, 8)]
private def creditPflCpi (mem : Ptr → UInt8) (inv : CpiInvocation) : UInt64 × (Ptr → UInt8) :=
  match inv.infos[1]? with
  | some p => (0, memWriteU64 mem (p.dataPtr + PflOff.capital)
      (memReadU64 mem (p.dataPtr + PflOff.capital) + memReadU64 mem (inv.dataPtr + 1)))
  | none => (1, mem)
private def ammClearCpi (mem : Ptr → UInt8) (inv : CpiInvocation) : UInt64 × (Ptr → UInt8) :=
  match inv.infos[0]? with
  | some a => (0, memWriteU64 (memWriteU64 mem (a.dataPtr + AmmOff.exitRequestSlot) 0)
      (a.dataPtr + AmmOff.exitUnlockSlot) 0)
  | none => (1, mem)
private def privMap (ps : List Ptr) (fs : List (Bool × Bool)) : UInt64 → Option (Bool × Bool) :=
  pinCpiCallerSlots fun p => ((ps.zip fs).map fun (q, f) => (q + 72, f)).lookup p

/-- Pre-deposit state at `slot = 10` (`exitUnlockSlot = 10`, `totalPendingShares = 600 > 0`). -/
def depPreStateAt (sl : UInt64) : SvmState :=
  { mem := treeMem depTree, slot := sl, callerProgramId := LeanSVM.Verify.pubkeyToBytes (pk 404),
    callerSlotPrivileges := privMap ds [(false, true), (false, true), (true, false), (false, true),
      (false, true), (false, true), (false, false), (false, true), (false, false), (false, false)],
    cpiHandler := creditPflCpi }

/-- Op 8 state constructed from post-deposit `vault` and `vaultPfl` (`slot = 10`, `exitUnlockSlot = 10`). -/
def op8StateAt (sl totSh pend cap lockMm : UInt64) : SvmState :=
  { mem := treeMem (op8Tree totSh pend cap lockMm), slot := sl,
    callerProgramId := LeanSVM.Verify.pubkeyToBytes (pk 404),
    callerSlotPrivileges := privMap os [(false, false), (false, false), (false, false),
      (false, false), (false, true)],
    cpiHandler := ammClearCpi }


/-- (a) Control: without a deposit, at slot 9 (< exitUnlockSlot 10) with Alice's 600 pending shares,
    Op 8 rejects (515): the instantaneous shortfall gate holds (pendVal 1200 > free 1000). -/
theorem w1_control_no_deposit_rejects :
    (match PercolatorVault.dispatch ACC_MEM_LO (op8StateAt 9 1000 600 1000 1000) with
     | .err c _ => c == VErr.withdrawAlreadyPending | .ok _ _ => false) = true := by decide +kernel

/-- (b) Bob's DepositVault at slot 9 clears the shortfall (same fixture as Toly's step 1, slot 9). -/
theorem w1_deposit_at_9_ok :
    (match PercolatorVault.dispatch ACC_MEM_LO (depPreStateAt 9) with
     | .err _ _ => false
     | .ok () p => p.readU64 (ds[0]! + 88 + PvOff.totalShares) == 1500 &&
       p.readU64 (ds[0]! + 88 + PvOff.totalPendingShares) == 600 &&
       p.readU64 (ds[5]! + 88 + PflOff.capital) == 2000 &&
       p.readU64 (ds[5]! + 88 + PflOff.totalLockedMm) == 1000) = true := by decide +kernel

/-- (c) Residual: on the post-deposit vault, one slot BEFORE unlock, with totalPendingShares = 600 > 0,
    Op 8 SUCCEEDS and zeroes the AMM's exitRequestSlot and exitUnlockSlot. -/
theorem w1_op8_one_slot_before_unlock_cancels :
    (match PercolatorVault.dispatch ACC_MEM_LO (op8StateAt 9 1500 600 2000 1000) with
     | .ok () p => p.readU64 (os[4]! + 88 + AmmOff.exitRequestSlot) == 0 &&
       p.readU64 (os[4]! + 88 + AmmOff.exitUnlockSlot) == 0
     | .err _ _ => false) = true := by decide +kernel

/-- (d) Same state at slot 10 (= unlock) rejects: the 12262dc guard (Toly's step 2), for contrast. -/
theorem w1_op8_at_unlock_rejects :
    (match PercolatorVault.dispatch ACC_MEM_LO (op8StateAt 10 1500 600 2000 1000) with
     | .err c _ => c == VErr.withdrawAlreadyPending | .ok _ _ => false) = true := by decide +kernel

/-- (e) Op 8's pre-unlock success does not depend on how far before unlock: slot 6 (one slot
    after Alice's exitRequestSlot 5) also cancels. -/
theorem w1_op8_right_after_request_cancels :
    (match PercolatorVault.dispatch ACC_MEM_LO (op8StateAt 6 1500 600 2000 1000) with
     | .ok () p => p.readU64 (os[4]! + 88 + AmmOff.exitUnlockSlot) == 0
     | .err _ _ => false) = true := by decide +kernel

end TolyNewproofs2.W1

#print axioms TolyNewproofs2.W1.w1_control_no_deposit_rejects
#print axioms TolyNewproofs2.W1.w1_deposit_at_9_ok
#print axioms TolyNewproofs2.W1.w1_op8_one_slot_before_unlock_cancels
#print axioms TolyNewproofs2.W1.w1_op8_at_unlock_rejects
#print axioms TolyNewproofs2.W1.w1_op8_right_after_request_cancels
