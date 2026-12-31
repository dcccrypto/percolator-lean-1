import LeanSVM.Verify.TransactionStepWhere
import Percolator.Core.Audit.Exit
import Percolator.Core.Audit.Never
import Percolator.BufferPools.Audit.BufferPoolsDeposit
import Percolator.BufferPools.Audit.BufferPoolsHistory
import Percolator.BufferPools.Audit.BufferPoolsWithdraw

/-!
# When can the value of my share fall?

Over any history of Core and this program together, with any other programs in between, for a pool whose
`percolatorProg` is the real Core.

CROSS-MARGIN BUFFER POOL. The value of a share is what is behind the pool, the market's cross-margin buffer and what it
has lent, divided by all shares.
1. As long as the market is not resolved, it never falls, whoever deposits, leaves, forfeits or trades. Rounding goes
   to those who stay.
   WARNING: a loan counts here at its full amount, also when the losers who have to repay it are already broke.
   What I can take out NOW is only my share of the cash. That falls whenever cross-margin buffer is lent, how far says
   7, and leaving then gives up my part of the loan.
2. It falls at one moment only: when the market is resolved while money is still lent. The loan is written off. The
   fall is at most the loan, for those who are in the pool at that moment.
3. After that it never falls again.

7. The cash behind a share can fall, because the market may lend it, but only down to the part that the market may not
   lend: `10000 - maxFrontBps` of 10000 of the share's value. If it was below that already, it does not fall further.

BANKRUPTCY BUFFER POOL. The value of a share is the bankruptcy buffer divided by all shares.
4. It falls only when Core runs with a position in this market that lost more than its unpaid gain and its lock, and
   the bankruptcy buffer pays at most those losses together. (The owner's free money pays before the bankruptcy buffer:
   only a position that is broke costs the bankruptcy buffer something, see `Broke` in Core's `Portfolio` page.) The
   only such call is Op 12, which closes broke positions (`onlyOp12Pays` in `Proofs/ShareCore.lean`). A trade or a
   takeover takes nothing from the bankruptcy buffer, and neither does resolving the market. Nothing of what it paid
   comes back.
5. So over a history in which the bankruptcy buffer pays for no loss, it never falls.

BOTH.
6. The market's key for this money is the pool the whole time, and nobody can change it. (Nor the pool's own rules:
   `PoolRulesStay` in `BufferPoolsHistory`.) The market cannot be closed while anything is behind the pool.
   WARNING: the first 1000 shares of a pool stay locked for ever, and what is behind them stays too. So a market whose
   pool ever got a deposit can normally never be closed.

LEAVING ONE AFTER THE OTHER, both kinds. Several withdrawals from one pool that go through, one after the other, with
nothing else in between.
8. Everybody gets at least what they would have got as the first. So it does not pay to run first.
9. In a pool without a waiting time for withdrawals, waiting gains almost nothing either: at most one unit for each
   withdrawal before yours.
   With a waiting time this is false: what a request's limit keeps back goes to those who leave later. For example
   (arithmetic only, not a pool that was run): 3000 shares and a cash of 6000, two people who have requested 1000 shares
   each, with limits of 1000 and 2666. The second gets 2000 if they leave first, and 2500 if they leave after the other.
   It goes also to those who deposited after the request. Again arithmetic only: 200 shares and a cash of 200, A and B
   hold 100 each. A requests, so A's limit is 100. The cash grows to 240. C deposits 10,000. A leaves with 100. B's
   shares are then worth about 120 (140 without C), and C has about 19.8 of the 20 that A gave up.
WARNING: 8 and 9 do not say that your withdrawal goes through (for one withdrawal see `BufferPoolsWithdraw`, 1b and 6).
And between the withdrawals nothing else happens: a trade or a refresh can lend cross-margin buffer, and then who comes
later gets less.

CAN EVERYBODY GET OUT? Yes, both kinds, whether the market trades, winds down or is resolved, once the market does not
need the money: a cross-margin buffer pool once the market is resolved or owes no gains, a bankruptcy buffer pool once
its open positions ask nothing of the bankruptcy buffer (Core's page `PotPayout`): no contract is open, or the market's
share is 0.
10. Take any receipts whose waiting time is over (in a pool with a waiting time for withdrawals, after a request for
    all their shares), with something owed for each, in any order. One directly after the other, there is for each a
    withdrawal of all its shares, signed by its owner alone and naming a fitting least amount, that succeeds, also the
    last. No token account gets less than what was due to it had its receipts left first, and the vault pays out what
    the market's cash falls by.
    ASSUMED: only the programs sign for the vault and for the pool; the token's mint is in order and no account is
    larger than Solana allows; each withdrawal names ten different accounts, and a token account that can receive the
    money. And three things that hold on Solana:
    - the pool's mint is its DEX's mint: `InitPool` requires the DEX's mint, and no DEX changes its mint
      (`Core.Audit.Never`, 2b). It is asked only because here the two programs have separate histories;
    - the market account is not executable: only a loader makes an account executable, and only one of its own;
    - this program is not the token program: that address is taken.
WARNING: your part of the CASH only. Who leaves while cross-margin buffer is lent out gives up their part of the loan.
If their part of the cash is less than one unit, they are not among those above: see `BufferPoolsWithdraw`, 6.
WARNING: nothing else happens between the withdrawals: a trade or a refresh can lend cross-margin buffer.

WHAT THIS LEAVES OUT. 1 to 7 are about the value of one share, 8 and 9 compare what you get with what you would have
got first. None of them says what you get back for what you paid.
* Rounding: a deposit gives whole shares and a payout is in whole units, both rounded down. What I lose by that goes to
  the other shares.
* Locked shares: who makes the first deposit gives 1000 units for shares that belong to nobody.
* My own request: from the request on I am paid at most what my shares were worth then. So I share the losses after it
  and not the gains.

The premises of 1 to 7 hold in one history of the two real programs: `Proofs/ShareStoryEnd.lean`. Those of 8 and 9 hold
in the same history, where one receipt withdraws twice with the real Core: `Proofs/ShareRunExample.lean`. Those of 10
hold in that history with a second depositor: `Proofs/EverybodyOutExample.lean`.
-/
set_option autoImplicit false

namespace Percolator.BufferPools.Audit.ShareValue
open LeanSVM LeanSVM.Verify Percolator Percolator.BufferPoolsModule.Rec
open Percolator.BufferPoolsModule (PoolKind)
open Percolator.Core.Audit Percolator.Core.Audit.Headline

variable (poolsDep core : Deployment)

/-- One instruction of Core: the chain before and after it, its accounts and who signed. -/
structure CoreRun where
  before : Chain
  after : Chain
  metas : List TxAccMeta
  signers : List Pubkey

/-- What happens inside one step, as Core sees it, with the instructions of Core in it. No time passes, and Solana
    removes empty accounts only at the end of a transaction. -/
inductive CoreRuns : Chain → List CoreRun → Chain → Prop where
  | nil (c : Chain) : CoreRuns c [] c
  | core {c c' c'' metas sg data calls runs} (run : EntryStep core c (.ours metas sg data calls) c')
      (rest : CoreRuns c' runs c'') : CoreRuns c (⟨c, c', metas, sg⟩ :: runs) c''
  | other {c c' c'' p runs} (run : EntryStep core c (.other p) c') (rest : CoreRuns c' runs c'') : CoreRuns c runs c''

/-- One step of a history of both programs, and the instructions of Core that run in it. What one of the programs does
    looks to the other like instructions of strangers, with its own part, if it was called, in between.
    * An instruction of this program. Its calls to Core reach the real Core. A pool can name a false Core: then the
      program that it calls may call the real one, but only with the signatures that this program gave.
    * An instruction of Core, by itself or called by a third program. Nobody else signs for this program's addresses. If
      it calls this program (through a matcher), this program does not call Core: Solana does not let Core be entered
      twice.
    * An instruction of a third program. -/
inductive Step : Chain → TxEntry → List CoreRun → Chain → Prop where
  | crossMarginBuffer {c c' metas sg data calls runs}
      (run : EntryStepWhere poolsDep (Deployed core.progId core.entrypoint) c (.ours metas sg data calls) c')
      (forCore : CoreRuns core c runs c')
      (signed : ∀ r ∈ runs, ∀ k ∈ r.signers, poolsDep.isProgPda k →
        ∃ call ∈ calls, ∃ writable, call.hasAccount k writable true) : Step c (.ours metas sg data calls) runs c'
  | core {c c' metas sg data calls seen} (run : EntryStep core c (.ours metas sg data calls) c')
      (unsigned : ∀ k ∈ sg, ¬ poolsDep.isProgPda k) (forUs : HistoryPath (EntryStep poolsDep) c seen c')
      (once : ∀ metas sg data calls, .ours metas sg data calls ∈ seen →
        ∀ call ∈ calls, ¬ call.programIs core.progId) : Step c (.other core.progId) [⟨c, c', metas, sg⟩] c'
  | third {c c' p} (forUs : EntryStep poolsDep c (.other p) c') (forCore : EntryStep core c (.other p) c') :
      Step c (.other p) [] c'

/-- Any step, whatever Core does in it. -/
def AnyStep (c : Chain) (e : TxEntry) (c' : Chain) : Prop := ∃ runs, Step poolsDep core c e runs c'

def shares (c : Chain) (k : Pubkey) : Nat := (poolAt c k).totalShares.toNat
def marketOf (c : Chain) (k : Pubkey) : Rec.Market := marketAt c (poolAt c k).market

/-- The market of the pool `p` is there, it is the one that the pool was made for, and `k` is its key for this kind of
    money. -/
def PairedWith (p : Pool) (k : Pubkey) (c : Chain) : Prop :=
  let m := marketAt c p.market
  MarketOf c core.progId p.dex p.market ∧ m.marketId = p.marketId ∧
  (if p.poolKind = 0 then m.crossMarginBufferAuth else m.bankruptcyBufferAuth) = k

open Classical in
/-- What is behind the pool `p` at `k`: the cross-margin buffer with what it has lent, or the bankruptcy buffer.
    Nothing, if its market is gone. -/
noncomputable def backing (p : Pool) (k : Pubkey) (c : Chain) : Nat :=
  if ¬ PairedWith core p k c then 0
  else if p.poolKind = 0 then crossMarginTotal (marketAt c p.market) else (marketAt c p.market).bankruptcyBuffer.toNat

def Paired (c : Chain) (k : Pubkey) : Prop := PairedWith core (poolAt c k) k c
noncomputable def behind (c : Chain) (k : Pubkey) : Nat := backing core (poolAt c k) k c

/-- Two deployed programs, and in `c` a pool at `k` with shares, whose Core is the real one.
    Only this program can sign for the pool's address: nobody has a private key for it, and no other program passes it
    on as a signer. On Solana this is so for every address that a program derives. -/
def Pooled (c : Chain) (k : Pubkey) : Prop :=
  Reached BufferPoolsModule.dispatch poolsDep c ∧ Reached Percolator.Core.program core c ∧
      poolsDep.progId ≠ core.progId ∧
  IsRecord (c.acctOrEmpty k) poolsDep.progId Pool.size Pool.marker ∧ (poolAt c k).percolatorProg = core.progId ∧
  OnlyItSigns poolsDep k ∧ 0 < shares c k

/-- One share has at least as much behind it in `c'` as in `c`. -/
def NoLess (c c' : Chain) (k : Pubkey) : Prop :=
  0 < shares c' k ∧ behind core c k * shares c' k ≤ behind core c' k * shares c k

/-- 1. Cross-margin buffer: from any state to any later one where the market is still there and not resolved. -/
def CrossMarginBufferNeverFalls : Prop := ∀ (poolsDep core : Deployment) (k : Pubkey) (c c' : Chain) (es : List
    TxEntry),
  Pooled poolsDep core c k → (poolAt c k).poolKind = 0 → HistoryPath (AnyStep poolsDep core) c es c' →
      Paired core c' k →
  (marketOf c' k).status ≠ STATUS_RESOLVED → NoLess core c c' k

/-- 2. Cross-margin buffer: if a step resolves the market, no share is added in it, and one instruction of Core in it
    did that. The value falls at most by what was lent just before that instruction. (That is what was lent before the
    step, if Core ran only once in it.) -/
def ResolvingLosesTheLoan : Prop := ∀ (poolsDep core : Deployment) (k : Pubkey) (c c' : Chain) (e : TxEntry) runs,
  Pooled poolsDep core c k → (poolAt c k).poolKind = 0 → Step poolsDep core c e runs c' → Paired core c k →
  (marketOf c k).status ≠ STATUS_RESOLVED → (marketOf c' k).status = STATUS_RESOLVED →
  let m := (poolAt c k).market
  shares c' k ≤ shares c k ∧ ∃ r ∈ runs,
    (marketAt r.before m).status ≠ STATUS_RESOLVED ∧ (marketAt r.after m).status = STATUS_RESOLVED ∧
    behind core c k ≤ behind core c' k + (marketAt r.before m).crossMarginLent.toNat

/-- 3. Cross-margin buffer: after that. -/
def ResolvedNeverFalls : Prop := ∀ (poolsDep core : Deployment) (k : Pubkey) (c c' : Chain) (es : List TxEntry),
  Pooled poolsDep core c k → (poolAt c k).poolKind = 0 → HistoryPath (AnyStep poolsDep core) c es c' →
  (marketOf c k).status = STATUS_RESOLVED → NoLess core c c' k

/-- What the positions of the accounts of this instruction in the market of the pool `p` lost beyond their unpaid gains
    and locks. -/
def lostBeyond (p : Pool) (r : CoreRun) : Nat :=
  ((r.metas.map (·.key)).eraseDups.map fun a =>
    if PortfolioOf r.before core.progId p.dex a then shortIn r.before p.market a else 0).sum

/-- 4. Bankruptcy buffer: in one step the value of a share does not fall, or no share was added, and the bankruptcy
    buffer paid at most what the positions in the instructions of Core lost beyond their own money. So if Core did not
    run, it does not fall. -/
def BankruptcyBufferFallsOnlyByLosses : Prop :=
    ∀ (poolsDep core : Deployment) (k : Pubkey) (c c' : Chain) (e : TxEntry) runs,
  Pooled poolsDep core c k → (poolAt c k).poolKind ≠ 0 → Step poolsDep core c e runs c' → NoLess core c c' k ∨
  (shares c' k ≤ shares c k ∧
    behind core c k ≤ behind core c' k + (runs.map (lostBeyond core (poolAt c k))).sum)

/-- 5. Bankruptcy buffer: over a history in which Core takes from it only when the pool itself signs, for a withdrawal.
    -/
def BankruptcyBufferNeverFallsOtherwise : Prop :=
    ∀ (poolsDep core : Deployment) (k : Pubkey) (c c' : Chain) (es : List TxEntry),
  Pooled poolsDep core c k → (poolAt c k).poolKind ≠ 0 →
  HistoryPath (fun a e b => ∃ runs, Step poolsDep core a e runs b ∧
    ∀ r ∈ runs, k ∉ r.signers → backing core (poolAt a k) k r.before ≤ backing core (poolAt a k) k r.after) c es c' →
  NoLess core c c' k

/-- 6. In every step the market keeps the pool as its key, or an instruction of Core closed the market while nothing was
    behind the pool. -/
def TheKeyStays : Prop := ∀ (poolsDep core : Deployment) (k : Pubkey) (c c' : Chain) (e : TxEntry) runs,
  Pooled poolsDep core c k → Step poolsDep core c e runs c' → Paired core c k → Paired core c' k ∨ ∃ r ∈ runs,
    PairedWith core (poolAt c k) k r.before ∧ backing core (poolAt c k) k r.before = 0 ∧
    (r.after.acctOrEmpty (poolAt c k).market).data.size = 0

/-- 7. Cross-margin buffer: the cash behind one share does not fall, or it is still at least the part of the share's
    value at the start that the market may not lend. This holds from any state to any later one, also when the market is
    resolved. The limit is a rule of the market and never changes. -/
def CashStaysAboveTheLimit : Prop := ∀ (poolsDep core : Deployment) (k : Pubkey) (c c' : Chain) (es : List TxEntry),
  Pooled poolsDep core c k → (poolAt c k).poolKind = 0 → HistoryPath (AnyStep poolsDep core) c es c' →
  Paired core c k → Paired core c' k →
  let m := marketOf c k
  let cash' := (marketOf c' k).crossMarginBuffer.toNat
  m.crossMarginBuffer.toNat * shares c' k ≤ cash' * shares c k ∨
  crossMarginTotal m * (10000 - m.maxFrontBps.toNat) * shares c' k ≤ cash' * 10000 * shares c k

/-- Successful withdrawals from the pool `pool`, one after the other. Each sees the chain that the one before left, at
any slot (`wait`). Who withdraws, how many shares, to which account and in which order is free: the same person can
come several times. Core is the real one. Nothing else happens in between: no other instruction of either program. A
step of a history leaves `committed`, so this is how the calls follow each other there. -/
inductive Run (pid pool : Pubkey) {kind : PoolKind} : Chain → List (Withdraw kind) → Chain → Prop where
  | done (c : Chain) : Run pid pool c [] c
  | wait {c c' : Chain} {ds : List (Withdraw kind)} (slot : UInt64)
      (more : Run pid pool { c with slot := slot } ds c') : Run pid pool c ds c'
  | step {rest : List (Withdraw kind)} {c' : Chain} (d : Withdraw kind) (mine : d.pid = pid) (here : d.pool.key = pool)
      (ok : d.ok) (deployed : d.CoreIsDeployed) (more : Run pid pool d.committed rest c') :
      Run pid pool d.c (d :: rest) c'

/-- What the withdrawal `d` would have got at the chain `c`, before anybody left: the formula of its payout, read there.
    For the first withdrawal of a run it is what it gets. -/
def atStart {kind : PoolKind} (c : Chain) (d : Withdraw kind) : Nat :=
  payoutOf kind (poolAt c d.pool.key) (marketAt c (poolAt c d.pool.key).market) (receiptAt c d.receipt.key) d.shares

/-- 8. -/
def NobodyGetsLessByWaiting : Prop := ∀ (kind : PoolKind) (pid pool : Pubkey) (c c' : Chain)
    (ds : List (Withdraw kind)), Run pid pool c ds c' → ∀ d ∈ ds, atStart c d ≤ d.payout

/-- 9. `before` are the withdrawals before `d`. -/
def WaitingGainsOnlyRounding : Prop := ∀ (kind : PoolKind) (pid pool : Pubkey) (c c' : Chain)
    (before rest : List (Withdraw kind)) (d : Withdraw kind), Run pid pool c (before ++ d :: rest) c' →
  (poolAt c pool).withdrawDelaySlots = 0 → d.payout ≤ atStart c d + before.length

/-! ### Everybody leaves -/

/-- Receipts, each with the token account in which its owner wants the money. -/
abbrev Leavers := List (Pubkey × Pubkey)

/-- All shares of the receipt `r`. -/
def held (c : Chain) (r : Pubkey) : Nat := (receiptAt c r).shares.toNat
/-- What the shares of `r` are paid if `r` leaves first: their part of the cash, and after a request at most its
    limit. -/
def due (kind : BufferPoolsModule.PoolKind) (c : Chain) (pool r : Pubkey) : Nat :=
  let part := held c r * cashIn kind (marketOf c pool) / shares c pool
  if (poolAt c pool).withdrawDelaySlots = 0 then part else min part (receiptAt c r).exitCapPayout.toNat
/-- What is due to all receipts that name the token account `k`. -/
def dueTo (kind : BufferPoolsModule.PoolKind) (c : Chain) (pool : Pubkey) (all : Leavers) (k : Pubkey) : Nat :=
  ((all.filter fun b => decide (b.2 = k)).map fun b => due kind c pool b.1).sum

/-- One successful withdrawal after the other, in one slot: for each receipt of the list its owner, and nobody else,
    signs for all of its shares. The program that is asked for the money is the real Core. -/
inductive Leave (kind : BufferPoolsModule.PoolKind) (pid core pool : Pubkey) : Chain → Leavers → Chain → Prop where
  | done (c : Chain) : Leave kind pid core pool c [] c
  | step {r to : Pubkey} {rest : Leavers} {c' : Chain} (w : Withdraw kind) (mine : w.pid = pid)
      (real : w.core.key = core ∧ w.CoreIsDeployed) (here : w.pool.key = pool) (which : w.receipt.key = r)
      (into : w.dest.key = to) (signs : w.sg = [(receiptAt w.c r).owner]) (all : w.shares = held w.c r) (ok : w.ok)
      (more : Leave kind pid core pool w.after rest c') : Leave kind pid core pool w.c ((r, to) :: rest) c'

/-- The waiting times of `r` are over: after the deposit, and, in a pool that has one, after a request for all its
    shares. And the shares are worth at least one unit. (Who has less forfeits: `Forfeit`.) -/
structure MayLeave (kind : BufferPoolsModule.PoolKind) (c : Chain) (pid pool r : Pubkey) : Prop where
  receipt : IsReceipt c pid r ∧ (receiptAt c r).pool = pool
  worth : 0 < due kind c pool r
  deposit : (poolAt c pool).cooldownSlots ≠ 0 →
    (receiptAt c r).lastDepositSlot.toNat + (poolAt c pool).cooldownSlots.toNat ≤ c.slot.toNat
  request : (poolAt c pool).withdrawDelaySlots ≠ 0 →
    (receiptAt c r).pendingWithdrawShares = (receiptAt c r).shares ∧ (receiptAt c r).withdrawUnlockSlot ≤ c.slot

/-- ASSUMED of the accounts, as they are on Solana: the ten accounts of each withdrawal differ, and each token account
    can receive the money and has room for it. -/
structure InOrder (c : Chain) (core pool : Pubkey) (all : Leavers) : Prop where
  once : (all.map (·.1)).Nodup
  differ : ∀ b ∈ all, let p := poolAt c pool
    [pool, b.1, (receiptAt c b.1).owner, p.dex, p.market, b.2, p.quoteMint, Never.vaultOf c p.dex, splTokenProgId,
      core].Nodup
  receive : ∀ b ∈ all, let to := c.acctOrEmpty b.2
    to.isInitSplTokenV1 ∧ to.splMint = (poolAt c pool).quoteMint ∧ to.splIsNative = 0 ∧ to.lamports ≠ 0 ∧
      to.executable = false ∧ tokens c b.2 + tokens c (Never.vaultOf c (poolAt c pool).dex) < 2 ^ 64

/-- 10. Everybody can leave a pool one after the other, and the last one is still paid. `TokenInOrder` asks that the
    vault is not frozen now: while it is frozen nobody is paid, and the shares stay. A cross-margin buffer pool: its
    market is resolved or owes no gains. Core keeps the cross-margin buffer that gains need. A bankruptcy buffer pool:
    its market's open positions ask nothing of the bankruptcy buffer. Core keeps what they ask. -/
def EverybodyLeavesThePool : Prop := ∀ (kind : BufferPoolsModule.PoolKind) (poolsDep core : Deployment) (c : Chain)
    (pool : Pubkey) (all : Leavers),
  Pooled poolsDep core c pool → Paired core c pool → (poolAt c pool).poolKind = kind.byte →
  let dex := (poolAt c pool).dex
  (dexAt c dex).quoteMint = (poolAt c pool).quoteMint →
  (c.acctOrEmpty (poolAt c pool).market).executable = false → poolsDep.progId ≠ splTokenProgId →
  OnlyItSigns core (Never.vaultOf c dex) → Exit.TokenInOrder c dex → InOrder c core.progId pool all →
  (∀ b ∈ all, MayLeave kind c poolsDep.progId pool b.1) →
  (kind = .crossMarginBuffer → (marketOf c pool).status = STATUS_RESOLVED ∨ (marketOf c pool).totalPosPnl = 0) →
  (kind = .bankruptcyBuffer → Positions.bankruptcyBufferAsks (marketOf c pool) = 0) →
  ∃ c', Leave kind poolsDep.progId core.progId pool c all c' ∧ c'.slot = c.slot ∧
    (∀ b ∈ all, held c' b.1 = 0 ∧ tokens c b.2 + dueTo kind c pool all b.2 ≤ tokens c' b.2) ∧
    tokens c' (Never.vaultOf c dex) + (cashIn kind (marketOf c pool) - cashIn kind (marketOf c' pool)) =
      tokens c (Never.vaultOf c dex)

def Promises : Prop :=
  CrossMarginBufferNeverFalls ∧ ResolvingLosesTheLoan ∧ ResolvedNeverFalls ∧ BankruptcyBufferFallsOnlyByLosses ∧
  BankruptcyBufferNeverFallsOtherwise ∧ TheKeyStays ∧ CashStaysAboveTheLimit ∧ NobodyGetsLessByWaiting ∧
  WaitingGainsOnlyRounding ∧ EverybodyLeavesThePool
end Percolator.BufferPools.Audit.ShareValue
