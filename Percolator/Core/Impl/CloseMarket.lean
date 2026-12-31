import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.HandlerClosesForm
import LeanSVM.Verify.HandlerForm
import Percolator.Records

/-! Core Op 26: anybody closes a resolved market that holds and owes nothing. -/
set_option autoImplicit false

namespace Percolator.Core.Impl.CloseMarket
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslPubkeyQuery
open Percolator
open Percolator.Rec (Market)

accounts CloseMarket := mkt, dest

open CloseMarket in
/-- Op 26: anybody closes a resolved market that holds and owes nothing. Its lamports go to the account that the
market names in `rentTo`.

Open interest, raw basis and lent cross-margin buffer are not read: in a resolved market nobody has a position any more
and nothing is lent (`Sane`). -/
@[inline] def closeMarketBase (_ : UInt64) : Handler 1 (Fin CloseMarket.count) 1 Unit Unit where
  targets := fun _ => mkt
  specs := [(mkt, Market.account { writable := true }), (dest, { writable := true })]
  errAlias := PErr.aliasedAccounts
  read := do
    check ((← ixLen) == 1) Err.invalidInstructionData
    check ((← Market.q.status mkt) == STATUS_RESOLVED) PErr.invalidStatus
    check (← same (Market.q.rentTo mkt) (.account dest)) PErr.ownerMismatch
    check ((← Market.q.activeLegs mkt) == 0 && (← Market.q.totalPosPnl mkt) == 0 &&
      (← Market.q.realizedPool mkt) == 0 && (← Market.q.crossMarginBuffer mkt) == 0 &&
      (← Market.q.bankruptcyBuffer mkt) == 0 && (← Market.q.rewardAccrued mkt) == 0) PErr.nonzeroState
  compute := fun _ _ => Pure.pure ()
  fields := fun _ _ _ _ => Writes.nil
  event := fun _ slot _ => ⟨26, slot, 0, 0, 0⟩

@[inline] def closeMarket (now : UInt64) : Handler 1 (Fin CloseMarket.count) 1 Unit Unit :=
  (closeMarketBase now).closes 0 CloseMarket.dest

end Percolator.Core.Impl.CloseMarket
