import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.HandlerForm
import LeanSVM.Verify.VerifiedCpiHandler
import Percolator.Records

/-!
# Core Ops 6, 8 and 24: somebody pays into a portfolio, or into a pot of a market

One handler for the three; they differ in the record that grows. The dex is only read.
-/
set_option autoImplicit false

namespace Percolator.Core.Impl.Deposit

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslPubkeyQuery
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open Percolator
open Percolator.Rec (Dex Market Portfolio)

accounts Deposit := dex, goal, payer, source, mint, vault, token

/-- What the instruction reads. -/
structure Seen where
  (amount held : UInt64)
  (decimals : UInt8)

open Deposit in
/-- `source` pays the amount to the vault of the dex; `payer` signs for it. Only SPL Token: Token-2022 is refused. -/
@[inline] def payment : SplTransferCall (Fin Deposit.count) Seen UInt64 where
  tokProg  := token
  src      := source
  mint     := mint
  dst      := vault
  auth     := .signer payer
  amount   := fun v _ => v.amount
  decimals := Seen.decimals
  programs := .classic

open Deposit in
/-- Ops 6, 8 and 24. Data: `[op, amount : u64]`. `record` is what the account `goal` must be, `dexOfGoal` and `open_`
    ask about it, `held` is the sum that grows and `set` writes it. -/
@[inline] def pay (op : UInt8) (record : AccountSpec (Fin Deposit.count))
    (dexOfGoal : Query (Fin Deposit.count) 9 Bool) (open_ : Query (Fin Deposit.count) 9 Unit)
    (held : Query (Fin Deposit.count) 9 UInt64) (set : UInt64 → Writes) (_ : UInt64) :
    Handler 1 (Fin Deposit.count) 9 Seen UInt64 where
  targets  := fun _ => goal
  specs    := [(payer, { signer := true }), (dex, Dex.account {}), (goal, record)]
  errAlias := PErr.aliasedAccounts
  read     := do
    Query.check (← dexOfGoal) PErr.dexMismatch
    open_
    Query.check (← same (Dex.q.quoteMint dex) (.account mint)) PErr.mintMismatch
    Query.check (← same (Dex.q.vaultPda dex) (.account vault)) PErr.vaultMismatch
    -- an account without lamports is gone after the transaction, with its tokens
    requireLamports source
    requireLamports vault
    let amount ← arg 1
    Query.check (amount > 0) PErr.invalidParams
    return ⟨amount, ← held, ← Dex.q.decimals dex⟩
  compute  := fun v _ => Scalar.add v.held v.amount
  fields   := fun _ _ _ sum => set sum
  event    := fun v _ _ => ⟨op.toUInt64, v.amount, 0, 0, 0⟩
  after    := splAfter payment

open Deposit in
/-- A pot of a market is paid into until the market is resolved. -/
@[inline] def notResolved : Query (Fin Deposit.count) 9 Unit := do
  let status ← Market.q.status goal
  Query.check (status == STATUS_ACTIVE || status == STATUS_WINDDOWN) PErr.invalidStatus

open Deposit in
@[inline] def collateral (now : UInt64) : Handler 1 (Fin Deposit.count) 9 Seen UInt64 :=
  pay IxOp.depositCollateral (Portfolio.accountOf Rec.Portfolio.accountSize { writable := true })
    (same (Portfolio.q.dex goal) (.account dex)) (Pure.pure ()) (Portfolio.q.capital goal)
    (fun v => Portfolio.Put.writes (.capital v) (.put 0 Rec.Portfolio.cleanWord .nil)) now

open Deposit in
@[inline] def crossMarginBuffer (now : UInt64) : Handler 1 (Fin Deposit.count) 9 Seen UInt64 :=
  pay IxOp.depositCrossMarginBuffer (Market.account { writable := true }) (same (Market.q.dex goal) (.account dex))
    notResolved (Market.q.crossMarginBuffer goal) (fun v => Market.set [.crossMarginBuffer v]) now

open Deposit in
@[inline] def bankruptcyBuffer (now : UInt64) : Handler 1 (Fin Deposit.count) 9 Seen UInt64 :=
  pay IxOp.depositBankruptcyBuffer (Market.account { writable := true }) (same (Market.q.dex goal) (.account dex))
    notResolved (Market.q.bankruptcyBuffer goal) (fun v => Market.set [.bankruptcyBuffer v]) now

end Percolator.Core.Impl.Deposit
