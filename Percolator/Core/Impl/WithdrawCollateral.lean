import LeanSVM.Verify.HandlerForm
import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.QueryShared
import Percolator.Core.Compiled.Places
import Percolator.Records

/-! Core Op 7: the owner takes free money out of a portfolio. -/
set_option autoImplicit false

namespace Percolator.Core.Impl.Withdraw
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open Percolator
open Percolator.Rec (Dex Portfolio)

/-! The markets of the open positions follow these. -/
accounts Withdraw := dex, pfl, owner, dest, mint, vault, token

/-- What Op 7 reads. -/
structure Seen where
  (amount free locked margin : UInt64)
  (decimals bump : UInt8)

open Withdraw

/-- The vault pays `amount` to `dest`. The vault is an address of this program, which signs for it. -/
@[inline] def payment : SplTransferCall (Fin Withdraw.count) Seen UInt64 where
  tokProg  := token
  src      := vault
  mint     := mint
  dst      := dest
  auth     := .pda vault TAG_DEX_VAULT dex Seen.bump
  amount   := fun v _ => v.amount
  decimals := Seen.decimals
  programs := .classic

/-- The new free money. With the locked money it must cover the initial margin. -/
@[inline] def left (v : Seen) : Scalar UInt64 := do
  Scalar.require (v.amount <= v.free) PErr.insufficientFunds
  let free ← Scalar.sub v.free v.amount
  let all ← Scalar.add free v.locked
  Scalar.require (all >= v.margin) PErr.insufficientMargin
  return free

/-- Every open position of the portfolio is ready. -/
@[inline, dsl_unroll] def positionsReady {ι : Type} {l : Nat} (pfl : ι) (now : UInt64) : Query ι l Unit :=
  Query.shared pfl (placesSpec now) (placesRun now) (placesRun_eq now)

/-- Op 7. Data: `[7, amount : u64]`, where 0 asks for all free money. -/
@[inline] def withdraw (now : UInt64) : Handler 1 (Fin Withdraw.count) 9 Seen UInt64 where
  targets  := fun _ => pfl
  specs    := [(dex, Dex.account {}), (pfl, Portfolio.accountOf Rec.Portfolio.accountSize { writable := true }),
    (owner, { signer := true })]
  distinct := []
  errAlias := PErr.aliasedAccounts
  read     := do
    Query.check (← same (Portfolio.q.dex pfl) (.account dex)) PErr.dexMismatch
    Query.check (← same (Portfolio.q.owner pfl) (.account owner)) PErr.ownerMismatch
    Query.check (← same (Dex.q.quoteMint dex) (.account mint)) PErr.mintMismatch
    Query.check (← same (Dex.q.vaultPda dex) (.account vault)) PErr.vaultMismatch
    -- an account without lamports is gone after the transaction, with its tokens
    requireLamports dest
    requireLamports vault
    let asked ← arg 1
    let free ← Portfolio.q.capital pfl
    let amount := if asked == 0 then free else asked
    Query.check (amount > 0) PErr.invalidParams
    positionsReady pfl now
    return ⟨amount, free, ← Portfolio.q.totalLockedMm pfl, ← Portfolio.q.totalIm pfl, ← Dex.q.decimals dex,
      ← Dex.q.vaultBump dex⟩
  compute  := fun v _ => left v
  fields   := fun _ _ _ free => Portfolio.Put.writes (.capital free) (.put 0 Rec.Portfolio.cleanWord .nil)
  event    := fun v _ _ => ⟨IxOp.withdrawCollateral.toUInt64, v.amount, 0, 0, 0⟩
  after    := splAfter payment

end Percolator.Core.Impl.Withdraw
