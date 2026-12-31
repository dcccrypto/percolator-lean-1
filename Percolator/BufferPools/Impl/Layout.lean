import Percolator.Layout
import Percolator.Records

/-!
# Percolator.BufferPools.Impl.Layout

Constants and error codes of `Percolator.BufferPoolsModule`.
-/

namespace Percolator.BufferPoolsModule

open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open Percolator

/-! ### Constants & Error Codes -/

def DEAD_POOL_SHARES    : UInt64 := 1_000              -- locked dead shares (anti-inflation, totalShares > 0)
def MAX_COOLDOWN_SLOTS : UInt64 := 1_512_000          -- ≈ 7 days at 400ms/slot
def MAX_WITHDRAW_DELAY_SLOTS : UInt64 := MAX_COOLDOWN_SLOTS -- ≈ 7 days at 400ms/slot

def EVT_POOL_INIT     : UInt64 := 51
def EVT_POOL_DEPOSIT  : UInt64 := 52
def EVT_POOL_WITHDRAW : UInt64 := 53
def EVT_POOL_CLOSE    : UInt64 := 54
def EVT_POOL_REQ_WITHDRAW    : UInt64 := 55
def EVT_POOL_CANCEL_WITHDRAW : UInt64 := 56
def EVT_POOL_FORFEIT  : UInt64 := 57

namespace IErr
  def progMismatch   : UInt64 := 500
  def dexMismatch    : UInt64 := 501
  def mktMismatch    : UInt64 := 502
  def mintMismatch   : UInt64 := 503
  def poolMismatch   : UInt64 := 504
  def cooldownActive : UInt64 := 505
  def authMismatch   : UInt64 := 506
  def pdaMismatch    : UInt64 := 507
  def poolWipedOut   : UInt64 := 508
  def sharesNonzero  : UInt64 := 509
  def minSharesNotMet : UInt64 := 510
  def withdrawNotRequested  : UInt64 := 511
  def withdrawExceedsRequest : UInt64 := 512
  def withdrawTimerActive   : UInt64 := 513
  def withdrawAlreadyPending : UInt64 := 514
  def minPayoutNotMet : UInt64 := 515
  def sharesWorthSomething : UInt64 := 516
end IErr

/-- The token program of every pool: SPL Token. This one definition refuses Token-2022. -/
abbrev poolTokenProg : LeanSVM.Verify.Pubkey := LeanSVM.Verify.splTokenProgId

/-- Core opcode a pool kind deposits through (`0` ⇒ Op 8 `DepositCrossMarginBuffer`, else Op 24
    `DepositBankruptcyBuffer`). -/
def poolDepositOp (kind : UInt8) : UInt8 :=
    if kind == 0 then IxOp.depositCrossMarginBuffer else IxOp.depositBankruptcyBuffer
/-- Core opcode a pool kind withdraws through (`0` ⇒ Op 9, else Op 25 `WithdrawBankruptcyBuffer`). -/
def poolWithdrawOp (kind : UInt8) : UInt8 :=
    if kind == 0 then IxOp.withdrawCrossMarginBuffer else IxOp.withdrawBankruptcyBuffer
/-- Offset of the pool's cash bucket in the record of a market (`0` ⇒ `crossMarginBuffer`, else `bankruptcyBuffer`). -/
def poolCashOff (kind : UInt8) : UInt64 :=
  if kind == 0 then Percolator.Rec.Market.crossMarginBufferOff else Percolator.Rec.Market.bankruptcyBufferOff

end Percolator.BufferPoolsModule
