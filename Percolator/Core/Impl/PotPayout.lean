import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.HandlerForm
import LeanSVM.Verify.VerifiedCpiHandler
import Percolator.Records
import Percolator.Core.Impl.Settle

/-!
# Core Op 9 `WithdrawInsurance` and Op 25 `WithdrawBuffer`: the key of a pot takes money out of it

One handler for both; the pot is which key and which sum of the market. The dex is only read.
While a market is active, and in the slot in which its wind-down starts, insurance that it needs to pay the gains it
owes cannot leave. After that it pays no gain any more (`Settle.payable`).
-/
set_option autoImplicit false

namespace Percolator.Core.Impl.PotPayout

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslPubkeyQuery
open LeanSVM.Verify.VerifiedCpiHandler
open Percolator
open Percolator.Rec (Dex Market)

accounts PotPayout := dex, mkt, auth, dest, mint, vault, token

/-- What the gains of a market need: what it owes, and what it has to pay them (`Settle.poolFunds`). Only insurance
    is part of that. -/
structure Backing where
  (lendBps cash owed lent : UInt64)

/-- What the instruction reads. The last four words are for the rule of the pot. -/
structure Seen where
  (amount held : UInt64)
  (decimals bump : UInt8)
  (lendBps cash owed lent : UInt64)

/-- What the market can pay winners with `insurance` in it. -/
@[inline] def funds (v : Seen) (insurance : UInt64) : Scalar UInt64 :=
  Settle.poolFunds ⟨0, 0, 0, 0, v.lendBps, false⟩ ⟨v.cash, insurance, v.owed, v.lent⟩

/-! How much has to stay in a pot: each pot has its own rule, which refuses a `rest` that is too small. -/

/-- Insurance: what the market can pay toward the gains it owes does not fall. -/
@[inline] def insuranceStays (v : Seen) (rest : UInt64) : Scalar Unit := do
  let before ← funds v v.held
  let after ← funds v rest
  Scalar.require (Settle.least v.owed before <= after) PErr.insufficientFunds

/-- Buffer and rewards: nothing has to stay. -/
@[inline] def nothingStays (_ : Seen) (_ : UInt64) : Scalar Unit := Scalar.pure ()

/-- What is left in the pot, if the pot's rule allows it. -/
@[inline] def left (stays : Seen → UInt64 → Scalar Unit) (v : Seen) : Scalar UInt64 := do
  Scalar.require (v.amount <= v.held) PErr.insufficientFunds
  let rest ← Scalar.sub v.held v.amount
  stays v rest
  return rest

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

open PotPayout in
/-- Ops 9 and 25. Data: `[op, amount : u64]`. `keyIsNobody` and `myKey` ask about the key of the pot, `held` is what
    the pot holds, `behind` and `stays` are its rule for what has to stay, and `set` writes what is left. -/
@[inline] def withdraw (op : UInt8) (keyIsNobody : Query (Fin PotPayout.count) 9 Bool)
    (myKey : Query (Fin PotPayout.count) 9 Bool) (held : Query (Fin PotPayout.count) 9 UInt64)
    (behind : Query (Fin PotPayout.count) 9 Backing) (stays : Seen → UInt64 → Scalar Unit) (set : UInt64 → Writes)
    (_ : UInt64) :
    Handler 1 (Fin PotPayout.count) 9 Seen UInt64 where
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
    let amount ← arg 1
    Query.check (amount > 0) PErr.invalidParams
    let b ← behind
    return ⟨amount, ← held, ← Dex.q.decimals dex, ← Dex.q.vaultBump dex, b.lendBps, b.cash, b.owed, b.lent⟩
  compute  := fun v _ => left stays v
  fields   := fun _ _ _ rest => set rest
  event    := fun v _ _ => ⟨op.toUInt64, v.amount, 0, 0, 0⟩
  after    := splAfter payment

open PotPayout in
/-- The insurance stands behind the gains of its market while that is active, and until the slot is over in which its
    wind-down starts: else money lent for one transaction could count as margin and leave in the same transaction. -/
@[inline] def insured (now : UInt64) : Query (Fin PotPayout.count) 9 Backing := do
  let status ← Market.q.status mkt
  let since ← Market.q.windDownSlot mkt
  let owed ← Market.q.totalPosPnl mkt
  return ⟨(← Market.q.maxFrontBps mkt).toUInt64, ← Market.q.realizedPool mkt,
    if status == STATUS_RESOLVED || (status == STATUS_WINDDOWN && since != now) then 0 else owed,
    ← Market.q.insFronted mkt⟩

open PotPayout in
@[inline] def insurance (now : UInt64) : Handler 1 (Fin PotPayout.count) 9 Seen UInt64 :=
  withdraw IxOp.withdrawInsurance (keyIsZero (Market.q.insuranceAuth mkt))
    (same (Market.q.insuranceAuth mkt) (.account auth)) (Market.q.insurance mkt)
    (insured now) insuranceStays (fun v => Market.set [.insurance v]) now

open PotPayout in
@[inline] def buffer (now : UInt64) : Handler 1 (Fin PotPayout.count) 9 Seen UInt64 :=
  withdraw IxOp.withdrawBuffer (keyIsZero (Market.q.bufferAuth mkt))
    (same (Market.q.bufferAuth mkt) (.account auth)) (Market.q.buffer mkt)
    -- the buffer's rule reads nothing
    (Query.pure ⟨0, 0, 0, 0⟩) nothingStays (fun v => Market.set [.buffer v]) now

end Percolator.Core.Impl.PotPayout
