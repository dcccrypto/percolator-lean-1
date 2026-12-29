import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.HandlerForm
import LeanSVM.Verify.VerifiedCpiHandler
import Percolator.Records

/-!
# Core Op 9 `WithdrawInsurance` and Op 25 `WithdrawBuffer`: the key of a pot takes money out of it

One handler for both; the pot is which key and which sum of the market. The dex is only read.
-/
set_option autoImplicit false

namespace Percolator.Core.Impl.PotPayout

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslPubkeyQuery
open LeanSVM.Verify.VerifiedCpiHandler
open Percolator
open Percolator.Rec (Dex Market)

accounts PotPayout := dex, mkt, auth, dest, mint, vault, token

/-- What the instruction reads. -/
structure Seen where
  (amount held : UInt64)
  (decimals bump : UInt8)

open PotPayout in
/-- The vault pays the amount to `dest`. The vault is an address of this program, which signs for it. Only SPL Token:
    Token-2022 is refused. -/
@[inline] def payment : SplTransferCall (Fin PotPayout.count) Seen UInt64 where
  tokProg  := token
  src      := vault
  mint     := mint
  dst      := dest
  auth     := .pda vault TAG_DEX_VAULT dex Seen.bump
  amount   := fun v _ => v.amount
  decimals := Seen.decimals
  programs := .classic

/-- What is left in the pot. -/
@[inline] def left (v : Seen) : Scalar UInt64 := do
  Scalar.require (v.amount <= v.held) PErr.insufficientFunds
  Scalar.sub v.held v.amount

open PotPayout in
/-- Ops 9 and 25. Data: `[op, amount : u64]`. `keyIsNobody` and `myKey` ask about the key of the pot, `held` is what
    the pot holds and `set` writes what is left. -/
@[inline] def withdraw (op : UInt8) (keyIsNobody : Query (Fin PotPayout.count) 9 Bool)
    (myKey : Query (Fin PotPayout.count) 9 Bool) (held : Query (Fin PotPayout.count) 9 UInt64)
    (over : Query (Fin PotPayout.count) 9 Bool) (set : UInt64 → Writes) (_ : UInt64) : Handler 1 (Fin PotPayout.count) 9 Seen UInt64 where
  targets  := fun _ => mkt
  specs    := [(auth, { signer := true }), (dex, Dex.account {}), (mkt, Market.account { writable := true })]
  errAlias := PErr.aliasedAccounts
  read     := do
    Query.check (← same (Market.q.dex mkt) (.account dex)) PErr.dexMismatch
    Query.check (← myKey) PErr.unauthorized
    Query.check (!(← keyIsNobody)) PErr.unauthorized
    Query.check (← same (Dex.q.quoteMint dex) (.account mint)) PErr.mintMismatch
    Query.check (← same (Dex.q.vaultPda dex) (.account vault)) PErr.vaultMismatch
    -- an account without lamports is gone after the transaction, with its tokens
    requireLamports dest
    requireLamports vault
    -- TEST ONLY: the strictest drip, nothing leaves until the market is over
    Query.check (← over) PErr.insufficientFunds
    let amount ← arg 1
    Query.check (amount > 0) PErr.invalidParams
    return ⟨amount, ← held, ← Dex.q.decimals dex, ← Dex.q.vaultBump dex⟩
  compute  := fun v _ => left v
  fields   := fun _ _ _ rest => set rest
  event    := fun v _ _ => ⟨op.toUInt64, v.amount, 0, 0, 0⟩
  after    := splAfter payment

open PotPayout in
@[inline] def insurance (now : UInt64) : Handler 1 (Fin PotPayout.count) 9 Seen UInt64 :=
  withdraw IxOp.withdrawInsurance (keyIsZero (Market.q.insuranceAuth mkt))
    (same (Market.q.insuranceAuth mkt) (.account auth)) (Market.q.insurance mkt)
    (do return (← Market.q.status mkt) == STATUS_RESOLVED && (← Market.q.activeLegs mkt) == 0) (fun v => Market.set [.insurance v]) now

open PotPayout in
@[inline] def buffer (now : UInt64) : Handler 1 (Fin PotPayout.count) 9 Seen UInt64 :=
  withdraw IxOp.withdrawBuffer (keyIsZero (Market.q.bufferAuth mkt))
    (same (Market.q.bufferAuth mkt) (.account auth)) (Market.q.buffer mkt)
    (do return (← Market.q.status mkt) == STATUS_RESOLVED && (← Market.q.activeLegs mkt) == 0) (fun v => Market.set [.buffer v]) now

end Percolator.Core.Impl.PotPayout
