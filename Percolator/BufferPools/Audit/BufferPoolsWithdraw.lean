import LeanSVM.Verify.CalleeAnswers
import LeanSVM.Verify.CalleeDeployed
import LeanSVM.Verify.TokenWords
import Percolator.Core.Audit.Accounts
import Percolator.Core.Audit.PotPayout
import Percolator.Core.Program
import Percolator.BufferPools.Audit.BufferPoolsClose
import Percolator.BufferPools.Audit.BufferPoolsForfeit
import Percolator.BufferPools.Audit.BufferPoolsInitPool
import Percolator.BufferPools.Audit.BufferPoolsRequest

/-!
# Cross-margin buffer Op 2 and Op 8 `Withdraw`

You give up shares and are paid their part of the cash that is in the market now: its cross-margin buffer (op 2) or its
bankruptcy buffer (op 8). In a pool with a waiting time for withdrawals, request the shares first
(`BufferPoolsRequest`). Accounts: pool (writable), receipt (writable), owner (signs), dex, market (writable), receiving
token account (writable), mint, vault (writable), token program, core program.
Data: `[op, shares : u64, least : u64]`. Data after the first 17 bytes is ignored.

**WARNING.** Money that the market has lent to winners at this moment is not counted. By leaving you give up your part
of it, also if it comes back later. So name the least that you accept: if it would be less, you are refused, and can
leave when the money is repaid. It is repaid when losing portfolios are refreshed. Anybody can do that, also in the same
transaction before the withdrawal. What a loser can never repay is written off when the market is resolved.

**WARNING.** A waiting payout can shrink until you are paid, and you cannot stop it. In a cross-margin buffer pool: when
a winner is paid and the losers have not paid yet, the market lends cross-margin buffer. Anybody can cause that by
refreshing the winner (Core's Op 10), and trades can too. The market's limit `maxFrontBps` says how much it may lend:
with 5000 a loan leaves at least half of a share's value in cash, with 0 nothing is lent, with 10000 all of it can be
lent (`ShareValue`, 7). The loan returns to the cross-margin buffer when the losers pay, and who has cancelled the
request keeps the share of it. In a bankruptcy buffer pool, broke positions can cost all of the bankruptcy buffer.

**WARNING.** Core lets cross-margin buffer leave only as far as the market does not need it for the gains it owes
(Core's page `PotPayout`). While winners are owed money that the market can pay only with it, a withdrawal from a
cross-margin buffer pool is refused, all or in part. Try fewer shares. Anybody can refresh the winners, which pays them;
else wait for them to be paid or to lose the gain, or for the market to be resolved.

**WARNING.** Core keeps the market's share of the open positions' worth in the bankruptcy buffer (`PotPayout`). A
withdrawal from a bankruptcy buffer pool that would take the bankruptcy buffer below it is refused, all or in part. Try
fewer shares, or wait for positions to close. Only once no contract is open in the market can everything leave.

Lent money does not lock you in by itself, unless all of the cross-margin buffer is lent, or so much that your part is
less than one unit.

**WARNING.** The pool accepts any program as Core. Only 1b and 7 are about the real one. And the receiving account
need not be yours: check it before you sign.
-/
set_option autoImplicit false

namespace Percolator.BufferPools.Audit
open LeanSVM LeanSVM.Verify Percolator.BufferPoolsModule
open Percolator.BufferPoolsModule.Rec (Pool Receipt)

svm_call Withdraw (kind : PoolKind) accounts BufferPoolsModule.Withdraw entry BufferPoolsModule.dispatch
  opcode kind.withdrawOp
  records pool : Pool, receipt : Receipt, mkt : Percolator.Rec.Market

/-- The cash that a market holds for this kind of pool. -/
def cashIn (kind : PoolKind) (m : Percolator.Rec.Market) : Nat :=
  match kind with | .crossMarginBuffer => m.crossMarginBuffer.toNat | .bankruptcyBuffer => m.bankruptcyBuffer.toNat

/-- Core's word for the same. -/
def potOf : PoolKind → Percolator.Core.Audit.PotPayout.Pot
  | .crossMarginBuffer => .crossMarginBuffer
  | .bankruptcyBuffer => .bankruptcyBuffer

/-- Of the market only this cash is different. -/
def OnlyCashChanges (kind : PoolKind) (old new : Percolator.Rec.Market) : Prop :=
  match kind with
  | .crossMarginBuffer => new = { old with crossMarginBuffer := new.crossMarginBuffer }
  | .bankruptcyBuffer => new = { old with bankruptcyBuffer := new.bankruptcyBuffer }

/-- `c₁` is what a called program is shown: the pool and the receipt have their new data, of the same length, and
    everything else is as it was, and the clock and the rent are the caller's. -/
def Shown (c c₁ : Chain) (pool receipt : Pubkey) : Prop :=
  c₁.sysvars = c.sysvars ∧ (∀ k, k ≠ pool → k ≠ receipt → c₁.acctOrEmpty k = c.acctOrEmpty k) ∧
  ∀ k, c₁.acctOrEmpty k = { c.acctOrEmpty k with data := (c₁.acctOrEmpty k).data } ∧
    (c₁.acctOrEmpty k).data.size = (c.acctOrEmpty k).data.size

/-- What a call into another program does to the account `k` of ours that we do not write ourselves: its data and owner
    stay, and it has no fewer lamports. An account that is handed over to this program is blank, so it is neither a pool
    nor a receipt. -/
def Untouched (c c' : Chain) (pid k : Pubkey) : Prop :=
  let old := c.acctOrEmpty k
  let new := c'.acctOrEmpty k
  if old.owner = pid then new = { old with lamports := new.lamports } ∧ old.lamports ≤ new.lamports
  else new.owner = pid → byteArrayReadU32 new.data 0 = 0

/-- The payout, from what a withdrawal reads: your shares' part of the cash, rounded down. In a pool with a waiting
    time, after a request: never more than the same part of the limit that the request fixed. A function of its own, so
    that `ShareValue` can read it on an earlier chain. -/
def payoutOf (kind : PoolKind) (pool : Pool) (mkt : Percolator.Rec.Market) (receipt : Receipt) (shares : Nat) : Nat :=
  let part := shares * cashIn kind mkt / pool.totalShares.toNat
  if pool.withdrawDelaySlots ≠ 0 then
    min part (shares * receipt.exitCapPayout.toNat / receipt.pendingWithdrawShares.toNat)
  else part

namespace Withdraw
variable {kind : PoolKind} (d : Withdraw kind)
/-- The shares that you give up, and the least that you accept for them. -/
def shares : Nat := (byteArrayReadU64 d.ix 1).toNat
def least : Nat := (byteArrayReadU64 d.ix 9).toNat
def total : Nat := d.pool.before.totalShares.toNat
def requested : Nat := d.receipt.before.pendingWithdrawShares.toNat
/-- A pool with a waiting time for withdrawals pays only requested shares. -/
def waits : Prop := d.pool.before.withdrawDelaySlots ≠ 0
instance : Decidable d.waits := inferInstanceAs (Decidable (_ ≠ _))
def cash : Nat := cashIn kind d.mkt.before
/-- Your shares' part of the cash, rounded down. After a request: never more than the same part of the limit that the
    request fixed. So the cash for each share of the others does not fall when this is taken from it
    (`othersDoNotLose` in `Proofs/WithdrawPromises.lean`). That it is taken from it holds with the real Core (7). -/
def payout : Nat := payoutOf kind d.pool.before d.mkt.before d.receipt.before d.shares

/-- The pool signs with its own address, made of its kind, its market and its two waiting times. -/
def PoolCanSign : Prop :=
  let p := d.pool.before
  DslPdaExt.IsProgramAddress (u32ToLeBytes kind.tag ++ pubkeyToBytes p.market ++ u64ToLeBytes p.cooldownSlots ++
    u64ToLeBytes p.withdrawDelaySlots) p.bump d.pid d.pool.key

/-- The call is well formed: ten different accounts, writable where needed, and the owner signed. They belong together,
    and Core is another program. The token program is `poolTokenProg`: SPL Token only, no Token-2022. -/
def WellFormed : Prop :=
  d.metas.length = 10 ∧ 17 ≤ d.ix.size ∧ d.Distinct ∧ d.owner.signed ∧
  IsRecord d.receipt.old d.pid Receipt.size Receipt.marker ∧ d.receipt.before.pool = d.pool.key ∧
  d.receipt.before.owner = d.owner.key ∧
  IsRecord d.pool.old d.pid Pool.size Pool.marker ∧ d.pool.before.market = d.mkt.key ∧
  d.pool.before.dex = d.dex.key ∧ d.pool.before.quoteMint = d.mint.key ∧
  d.pool.before.percolatorProg = d.core.key ∧ d.core.key ≠ d.pid ∧
  d.pool.before.poolKind = kind.byte ∧ d.PoolCanSign ∧
  (d.pool.writable ∧ d.receipt.writable ∧ d.mkt.writable ∧ d.dest.writable ∧ d.vault.writable) ∧
  d.token.key = poolTokenProg

/-- The pool's market is there: not closed, and not replaced by a new one at the same address. -/
def MarketLives : Prop := d.mkt.old.lamports ≠ 0 ∧ IsMarketOf d.pool.before d.mkt

/-- At least one share, at most what the receipt holds. The waiting time after the last deposit is over. In a pool with
    a waiting time for withdrawals: at most what was requested, and that time is over too. -/
def Due : Prop :=
  0 < d.shares ∧ d.shares ≤ d.receipt.before.shares.toNat ∧ d.receipt.before.shares.toNat ≤ d.total ∧
  (d.pool.before.cooldownSlots ≠ 0 →
    d.receipt.before.lastDepositSlot.toNat + d.pool.before.cooldownSlots.toNat ≤ d.c.slot.toNat) ∧
  (d.waits → d.shares ≤ d.requested ∧ d.receipt.before.withdrawUnlockSlot ≤ d.c.slot)

/-- Who may withdraw, and when. The least that you accept is at least 1. The state of the market and its price do not
    matter, and nobody else has to agree. -/
def Allowed : Prop := d.WellFormed ∧ d.MarketLives ∧ d.Due ∧ 0 < d.least ∧ d.least ≤ d.payout

/-- What Core is asked: the accounts (writable, signer) and the data. Only the pool signs. -/
def asked : List (Pubkey × Bool × Bool) :=
  [(d.dex.key, false, false), (d.mkt.key, true, false), (d.pool.key, false, true), (d.dest.key, true, false),
   (d.mint.key, false, false), (d.vault.key, true, false), (d.token.key, false, false)]
def request : List UInt8 :=
  (match kind with | .crossMarginBuffer => 9 | .bankruptcyBuffer => 25) :: u64ToLeBytes (UInt64.ofNat d.payout)

/-- Core accepts this payment, whatever program it is. The accounts that Core may write to are not programs. -/
def CoreAccepts : Prop :=
  (∀ a ∈ [d.mkt.old, d.dest.old, d.vault.old], a.executable = false) ∧
  ∀ c₁, Shown d.c c₁ d.pool.key d.receipt.key → Accepts d.cpi d.core.key d.request d.asked c₁

/-- The program that the pool names as Core runs Percolator Core, and what it writes comes back. This is about what is
    deployed, so it is assumed. -/
def CoreIsDeployed : Prop := Deployed d.core.key Percolator.Core.program d.cpi d.linked

/-- The real Core would pay: its own page `PotPayout` allows this call (`Allowed`) and finds the token accounts in
    order (`TokensReady`). None of the three accounts that Core may write to is a program, this program is not the
    token program, and no account is larger than Solana allows. -/
def CoreWouldPay : Prop :=
  (∃ call : Percolator.Core.Audit.PotPayout.Call (potOf kind), call.c = d.c ∧ call.pid = d.core.key ∧
    call.sg = [d.pool.key] ∧ call.metas = metasOf d.asked ∧ call.ix = ⟨d.request.toArray⟩ ∧
    call.Allowed ∧ call.TokensReady) ∧
  (∀ a ∈ [d.mkt.old, d.dest.old, d.vault.old], a.executable = false) ∧ d.pid ≠ splTokenProgId ∧
  ∀ a ∈ d.asked, (d.c.acctOrEmpty a.1).data.size ≤ MAX_PERMITTED_DATA_LENGTH

/-- ASSUMED about Solana, and only for 1b: a call of the real Core that would succeed does succeed (`AnswersIfRuns`). -/
def CoreAnswers : Prop := ∀ c₁, Shown d.c c₁ d.pool.key d.receipt.key →
  AnswersIfRuns d.cpi d.pid d.core.key Percolator.Core.program d.request d.asked c₁

/-- All that 6 asks. `w` withdraws all shares of a receipt for at least 1 and `f` forfeits them: the same owner,
    accounts and moment, both well formed. The waiting times are over (`Due`). If the pool has one for withdrawals, all
    shares were requested, for a limit above 0, as every request has (`Request.Allowed`). Core accepts a payment.
    (`LiveChain`: no account is stored without lamports. Solana guarantees it at the start of a transaction.) -/
def Leaves (w : Withdraw kind) (f : Forfeit) : Prop :=
  (w.c, w.pid, w.pool.key, w.receipt.key, w.owner.key, w.mkt.key) =
    (f.c, f.pid, f.pool.key, f.receipt.key, f.owner.key, f.mkt.key) ∧
  w.WellFormed ∧ f.WellFormed ∧ w.Due ∧ w.shares = w.receipt.before.shares.toNat ∧ w.least = 1 ∧
  (w.waits → w.requested = w.shares ∧ w.receipt.before.exitCapPayout ≠ 0) ∧
  (0 < w.payout → w.CoreAccepts) ∧ LiveChain w.c
end Withdraw

/-- 1. Only the owner can withdraw, and only when it is allowed. So shares are never given up for nothing. When it is
    allowed and Core accepts, it succeeds. So a request leads out, if Core accepts: whoever requested shares can
    withdraw them, all or a part, when the waiting time is over (`leadsOut` in `Proofs/WithdrawAfterRequest.lean`). -/
def Withdraw.OnlyAndAlwaysIfAllowed : Prop := Withdraw.ExactlyThisManyAccounts ∧
  ∀ {kind} (d : Withdraw kind), (d.ok → d.Allowed) ∧ (d.Allowed → d.CoreAccepts → d.ok)

/-- 1b. If Core is the real one, its own visible conditions are enough: it is a live market that names this pool,
    there is enough in it, no gain needs that money (cross-margin buffer) and the open positions do not ask for it
    (bankruptcy buffer), the token accounts are in order. Then an allowed withdrawal succeeds. Nothing is assumed
    about what Core answers, only that Solana runs a call that would succeed. -/
def Withdraw.SucceedsWithTheRealCore : Prop := ∀ {kind} (d : Withdraw kind),
  d.Allowed → d.CoreWouldPay → d.CoreAnswers → d.ok

/-- 2. Core is asked once, for exactly the payout, to the account that you named, and accepted it. Only the pool
    signs. -/
def Withdraw.AsksCoreForThePayout : Prop := ∀ {kind} (d : Withdraw kind), d.ok → ∃ made, d.calls = [made] ∧
  made.Is d.core.key d.asked d.request

/-- 3. The pool has exactly these shares fewer. Nothing else of it changes, and it is still a pool. -/
def Withdraw.PoolHasFewer : Prop := ∀ {kind} (d : Withdraw kind), d.ok →
  d.pool.after = { d.pool.before with totalShares := d.pool.after.totalShares } ∧
  d.pool.after.totalShares.toNat + d.shares = d.total ∧
  d.pool.OnlyDataChanges ∧ IsRecord d.pool.new d.pid Pool.size Pool.marker

/-- 4. The receipt has exactly these shares fewer. In a pool with a waiting time, the request and its limit shrink with
    them, so nothing can be used twice, and a request that is used up is gone. The reward time goes on. -/
def Withdraw.ReceiptHasFewer : Prop := ∀ {kind} (d : Withdraw kind), d.ok →
  let old := d.receipt.before
  let new := d.receipt.after
  let used := new.pendingWithdrawShares = 0
  let rest := { old with shares := new.shares, minShares := min old.minShares new.shares }
  new.shares.toNat + d.shares = old.shares.toNat ∧
  d.receipt.OnlyDataChanges ∧ IsRecord d.receipt.new d.pid Receipt.size Receipt.marker ∧
  (¬ d.waits → new = rest) ∧
  (d.waits → new.pendingWithdrawShares.toNat + d.shares = d.requested ∧
    new = { rest with
      pendingWithdrawShares := new.pendingWithdrawShares, exitCapPayout := new.exitCapPayout
      withdrawUnlockSlot := if used then 0 else old.withdrawUnlockSlot } ∧
    new.exitCapPayout.toNat = if used then 0 else
      old.exitCapPayout.toNat - d.shares * old.exitCapPayout.toNat / d.requested)

/-- 5. Only five accounts change: the pool and the receipt, and the three that Core may write to, so the market, the
    receiving account and the vault. If one of those three belongs to this program, it keeps its data and
    owner and loses no lamports (`Untouched`). This holds whatever program is in Core's place. -/
def Withdraw.NothingElse : Prop := ∀ {kind} (d : Withdraw kind), d.ok →
  d.OnlyChanges [d.pool.key, d.receipt.key, d.mkt.key, d.dest.key, d.vault.key] ∧
  ∀ k, k ≠ d.pool.key → k ≠ d.receipt.key → Untouched d.c d.committed d.pid k

/-- 6. Nobody is stuck. Whoever holds shares, once the waiting times are over, can withdraw all of them for at least 1,
    or forfeit them. There is one exception: cross-margin buffer is lent out, and so much that their part of the rest is
    less than one unit. What it asks is `Leaves`. (The pool has at least the shares of the receipt, as `Due` asks: over
    any history it does, `SharesAreCovered`.) -/
def Withdraw.NobodyIsStuck : Prop := ∀ {kind} (w : Withdraw kind) (f : Forfeit), w.Leaves f →
  w.ok ∨ f.ok ∨ w.MarketLives ∧ w.payout = 0 ∧ kind = .crossMarginBuffer ∧ w.mkt.before.crossMarginLent ≠ 0

/-- 7. If Core is the real one, the payout arrives: exactly it leaves the vault for the account that you named, the
    market has exactly that much less for this kind of pool and is otherwise the same, also what is lent out, and Core
    stays solvent: if its vault covered all the money that Core records for this dex, it still does. `committed` is the
    chain right after the instruction. -/
def Withdraw.ThePayoutArrives : Prop := ∀ {kind} (d : Withdraw kind), d.ok → d.CoreIsDeployed →
  Transferred d.c d.committed d.pool.before.quoteMint d.vault.key d.dest.key d.vault.key (UInt64.ofNat d.payout) ∧
  cashIn kind (Percolator.Core.Audit.marketAt d.committed d.mkt.key) + d.payout = d.cash ∧
  OnlyCashChanges kind d.mkt.before (Percolator.Core.Audit.marketAt d.committed d.mkt.key) ∧
  (Percolator.Core.Audit.VaultCovers d.c d.core.key d.dex.key d.vault.key →
    Percolator.Core.Audit.VaultCovers d.committed d.core.key d.dex.key d.vault.key)

/-- 8. There are examples that work, for both kinds, with a waiting time and without, and while money is lent out. (Core
    is a stand-in there, that accepts and moves no money.) There are attempts that meet all that 6 asks, for both kinds
    and with a waiting time, and for both kinds one with the real Core that meets all that 1b and 7 ask. -/
def Withdraw.SomeCallSucceeds : Prop :=
  (∀ kind, (∃ d : Withdraw kind, d.ok ∧ d.waits) ∧ ∃ d : Withdraw kind, d.ok ∧ ¬ d.waits) ∧
  (∃ d : Withdraw .crossMarginBuffer, d.ok ∧ d.mkt.before.crossMarginLent ≠ 0) ∧
  (∀ kind, ∃ (w : Withdraw kind) (f : Forfeit), w.Leaves f ∧ ¬ w.waits ∧ 0 < w.payout) ∧
  (∃ (w : Withdraw .crossMarginBuffer) (f : Forfeit), w.Leaves f ∧ w.waits ∧ 0 < w.payout) ∧
  ∀ kind, ∃ d : Withdraw kind, d.ok ∧ d.Allowed ∧ d.CoreWouldPay ∧ d.CoreAnswers ∧ d.CoreIsDeployed ∧
    Percolator.Core.Audit.VaultCovers d.c d.core.key d.dex.key d.vault.key

def Withdraw.Promises : Prop :=
  OnlyAndAlwaysIfAllowed ∧ SucceedsWithTheRealCore ∧ AsksCoreForThePayout ∧ PoolHasFewer ∧ ReceiptHasFewer ∧
  NothingElse ∧ NobodyIsStuck ∧ ThePayoutArrives ∧ SomeCallSucceeds
end Percolator.BufferPools.Audit
