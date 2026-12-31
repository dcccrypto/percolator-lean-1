import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.HandlerForm
import Percolator.Records

/-! Core Op 14: anybody starts to wind down a market whose price is too old. -/
set_option autoImplicit false

namespace Percolator.Core.Impl.StartWindDown
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query
open Percolator
open Percolator.Rec (Market)

accounts Down := mkt

/-- What Op 14 reads. -/
structure Seen where
  (reserved : UInt8) (maxFrontBps : UInt16) (last maxAge : UInt64)

open Down in
/-- Op 14. The status changes, and the market remembers the slot. -/
@[inline] def windDown (_ : UInt64) : Handler 1 (Fin Down.count) 1 Seen Unit where
  targets := fun _ => mkt
  specs := [(mkt, Market.account { writable := true })]
  errAlias := PErr.aliasedAccounts
  read := do
    check ((← ixLen) == 1) Err.invalidInstructionData
    check ((← Market.q.status mkt) == STATUS_ACTIVE) PErr.invalidStatus
    -- the first word holds the marker, `status`, `reserved` and `maxFrontBps`; a store of it keeps the last two
    let first ← word mkt 0
    return ⟨← Market.q.reserved mkt, (first >>> 48).toUInt16, ← Market.q.lastOracleSlot mkt,
      ← Market.q.maxStaleness mkt⟩
  compute := fun v slot => Scalar.require (v.last <= slot && v.maxAge < slot - v.last) PErr.oracleNotStale
  fields := fun _ v slot _ => Market.set [.header STATUS_WINDDOWN v.reserved v.maxFrontBps, .windDownSlot slot]
  event := fun v slot _ => ⟨14, slot, v.last, 0, 0⟩

end Percolator.Core.Impl.StartWindDown
