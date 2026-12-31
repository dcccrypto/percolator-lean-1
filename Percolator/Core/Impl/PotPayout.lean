import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.HandlerForm
import LeanSVM.Verify.VerifiedCpiHandler
import Percolator.Records
import Percolator.Core.Impl.Settle

/-!
# Core Op 9 `WithdrawCrossMarginBuffer` and Op 25 `WithdrawBankruptcyBuffer`: the key of a pot takes money out of it

One handler for both; the pot is which key and which sum of the market. The dex is only read.
While a market is not resolved, cross-margin buffer that it needs to pay the gains it owes cannot leave.
While positions are open, the bankruptcy buffer cannot fall below the market's share of what they are worth, and none of
it leaves while a side has units but no contract.
-/
set_option autoImplicit false

namespace Percolator.Core.Impl.PotPayout

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslPubkeyQuery
open LeanSVM.Verify.VerifiedCpiHandler
open Percolator
open Percolator.Rec (Dex Market)

accounts PotPayout := dex, mkt, auth, dest, mint, vault, token

/-- What the rules of the pots read. Each pot fills its own words. -/
structure Backing where
  /-- Cross-margin buffer: what the gains of the market need, what it owes, and what it has to pay them
      (`Settle.poolFunds`). -/
  (lendBps cash owed lent : UInt64 := 0)
  /-- Bankruptcy buffer: the price, the contracts of both sides, and the share of their value that stays. -/
  (mark longs shorts stayBps : UInt64 := 0)
  /-- Bankruptcy buffer: a side has units but no contract. Those positions are not cleared yet (`ClearPosition`). -/
  (uncleared : Bool := false)

/-- What the instruction reads. -/
structure Seen where
  (amount held : UInt64)
  (decimals bump : UInt8)
  (backing : Backing)

/-- What the market can pay winners with `crossMarginBuffer` in it. -/
@[inline] def funds (v : Seen) (crossMarginBuffer : UInt64) : Scalar UInt64 :=
  let b := v.backing
  Settle.poolFunds ⟨0, 0, 0, 0, b.lendBps, false⟩ ⟨b.cash, crossMarginBuffer, b.owed, b.lent⟩

/-! How much has to stay in a pot: each pot has its own rule, which refuses a `rest` that is too small. -/

/-- Cross-margin buffer: what the market can pay toward the gains it owes does not fall. -/
@[inline] def crossMarginBufferStays (v : Seen) (rest : UInt64) : Scalar Unit := do
  let before ← funds v v.held
  let after ← funds v rest
  Scalar.require (Settle.least v.backing.owed before <= after) PErr.insufficientFunds

/-- Bankruptcy buffer: the market's share of what the open positions of the larger side are worth, rounded up. All of it
    stays while positions without a contract are not cleared: their losses may not be booked yet. -/
@[inline] def bankruptcyBufferStays (v : Seen) (rest : UInt64) : Scalar Unit := do
  let b := v.backing
  Scalar.require (b.uncleared = false) PErr.insufficientFunds
  let need ← Settle.shareOfValue b.mark (Settle.greatest b.longs b.shorts) b.stayBps
  Scalar.require (need <= rest) PErr.insufficientFunds

/-- Rewards: nothing has to stay. -/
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
    return ⟨amount, ← held, ← Dex.q.decimals dex, ← Dex.q.vaultBump dex, b⟩
  compute  := fun v _ => left stays v
  fields   := fun _ _ _ rest => set rest
  event    := fun v _ _ => ⟨op.toUInt64, v.amount, 0, 0, 0⟩
  after    := splAfter payment

open PotPayout in
/-- The cross-margin buffer stands behind the gains of its market until it is resolved. -/
@[inline] def crossMarginBacked : Query (Fin PotPayout.count) 9 Backing := do
  let status ← Market.q.status mkt
  let owed ← Market.q.totalPosPnl mkt
  return { lendBps := (← Market.q.maxFrontBps mkt).toUInt64, cash := ← Market.q.realizedPool mkt,
           owed := if status == STATUS_RESOLVED then 0 else owed, lent := ← Market.q.crossMarginLent mkt }

open PotPayout in
/-- The bankruptcy buffer stands behind the open positions of its market. -/
@[inline] def bankruptcyBacked : Query (Fin PotPayout.count) 9 Backing := do
  let longs ← Market.q.oiLong mkt
  let shorts ← Market.q.oiShort mkt
  let rawLong ← Market.q.rawBasisLong mkt
  let rawShort ← Market.q.rawBasisShort mkt
  return { mark := ← Market.q.markPrice mkt, longs, shorts, stayBps := ← Market.q.minBankruptcyBufferBps mkt,
           uncleared := longs == 0 && rawLong != 0 || shorts == 0 && rawShort != 0 }

open PotPayout in
@[inline] def crossMarginBuffer (now : UInt64) : Handler 1 (Fin PotPayout.count) 9 Seen UInt64 :=
  withdraw IxOp.withdrawCrossMarginBuffer (keyIsZero (Market.q.crossMarginBufferAuth mkt))
    (same (Market.q.crossMarginBufferAuth mkt) (.account auth)) (Market.q.crossMarginBuffer mkt)
    crossMarginBacked crossMarginBufferStays (fun v => Market.set [.crossMarginBuffer v]) now

open PotPayout in
@[inline] def bankruptcyBuffer (now : UInt64) : Handler 1 (Fin PotPayout.count) 9 Seen UInt64 :=
  withdraw IxOp.withdrawBankruptcyBuffer (keyIsZero (Market.q.bankruptcyBufferAuth mkt))
    (same (Market.q.bankruptcyBufferAuth mkt) (.account auth)) (Market.q.bankruptcyBuffer mkt)
    bankruptcyBacked bankruptcyBufferStays (fun v => Market.set [.bankruptcyBuffer v]) now

end Percolator.Core.Impl.PotPayout
