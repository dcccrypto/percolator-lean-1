import LeanSVM.Verify.PromiseHistory
import Percolator.Governance.Audit.History
import Percolator.IncentivesModule
import Percolator.Incentives.Audit.Vocabulary
import Percolator.Incentives.Audit.AddTarget
import Percolator.Incentives.Audit.Claim
import Percolator.Incentives.Audit.ApplyRate
import Percolator.Incentives.Audit.ApplyWeight
import Percolator.Incentives.Audit.Submit
import Percolator.Incentives.Audit.Veto

/-!
# Percolator.Incentives.Audit.History

Sentences over whole histories of the program.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify

/-- Every target, checkpoint, pool and marker is at the one address of its own fields. -/
def RecordsAtTheirAddress : Prop := ∀ (dep : Deployment) (c : Chain), Reached entry dep c → ∀ k : Pubkey,
  let a := c.acctOrEmpty k
  (IsRecord a dep.progId IncentiveTarget.size TARGET →
    let r := IncentiveTarget.readBytes a.data
    AtCanonical (u32ToLeBytes seedTarget ++ pubkeyToBytes r.cfg ++ pubkeyToBytes r.targetKey) dep.progId k) ∧
  (IsRecord a dep.progId ReceiptCheckpoint.size CHECKPOINT →
    let r := ReceiptCheckpoint.readBytes a.data
    AtCanonical (u32ToLeBytes seedCheckpoint ++ pubkeyToBytes r.cfg ++ pubkeyToBytes r.receiptKey) dep.progId k) ∧
  (IsRecord a dep.progId EpochPool.size POOL →
    let r := EpochPool.readBytes a.data
    AtCanonical (u32ToLeBytes seedPool ++ pubkeyToBytes r.target ++ u64ToLeBytes r.epoch) dep.progId k) ∧
  (IsRecord a dep.progId AppliedProposal.size MARKER →
    let r := AppliedProposal.readBytes a.data
    AtCanonical (u32ToLeBytes seedMarker ++ pubkeyToBytes r.cfg ++ pubkeyToBytes r.proposalKey) dep.progId k)

def poolAt (c : Chain) (k : Pubkey) : EpochPool := EpochPool.readBytes (c.acctOrEmpty k).data
def PoolIn (c : Chain) (pid k : Pubkey) : Prop := IsRecord (c.acctOrEmpty k) pid EpochPool.size POOL

/-- `k` is still the same pool in `c'`: what it names and may mint is as it was, and what it has minted only grew. -/
def SamePool (pid : Pubkey) (c c' : Chain) (k : Pubkey) : Prop :=
  let a := poolAt c k
  let b := poolAt c' k
  PoolIn c' pid k ∧ b.cfg = a.cfg ∧ b.target = a.target ∧ b.epoch = a.epoch ∧ b.epochMintCap = a.epochMintCap ∧
  a.totalMinted.toNat ≤ b.totalMinted.toNat

/-- No instruction closes a pool or changes what names it or what it may mint. With
`OpenPool.OnlyIf`, a pool opens only in its own epoch, so no vote changes what an opened pool may mint. -/
def PoolsKept : Prop := ∀ (dep : Deployment) (c c' : Chain) (history : List TxEntry) (k : Pubkey),
  Reached entry dep c → HistoryPath (EntryStep dep) c history c' → PoolIn c dep.progId k → SamePool dep.progId c c' k

def configAt (c : Chain) (k : Pubkey) : IncentiveConfig := IncentiveConfig.readBytes (c.acctOrEmpty k).data

/-- What the targets hold of the reserve: each the larger of the weight in force and the weight that waits. "In
force" is the weight that the record has: after a cut has taken force the record still has the old weight until a
pool is opened for the target or the next weight is applied to it, so that much stays held. -/
def heldBy (c : Chain) (targets : List Pubkey) : Nat :=
  (targets.map fun k =>
    let t := IncentiveTarget.readBytes (c.acctOrEmpty k).data
    reserved t.activeWeight t.pendingWeight t.pendingActivateEpoch).sum

/-- Targets of the distributor `cfg`, none named twice. -/
def TargetsOf (c : Chain) (pid cfg : Pubkey) (targets : List Pubkey) : Prop :=
  targets.Nodup ∧ ∀ k ∈ targets, IsRecord (c.acctOrEmpty k) pid IncentiveTarget.size TARGET ∧
    (IncentiveTarget.readBytes (c.acctOrEmpty k).data).cfg = cfg

/-- A distributor's reserve is at most the whole, and it is exactly what its targets hold: no targets hold more
together, and some hold all of it. So nothing is set aside for a target that is not there. -/
def ReserveExact : Prop := ∀ (dep : Deployment) (c : Chain) (cfg : Pubkey), Reached entry dep c →
  IsRecord (c.acctOrEmpty cfg) dep.progId IncentiveConfig.size CONFIG →
  (configAt c cfg).weightReserve.toNat ≤ FULL ∧
  (∀ targets, TargetsOf c dep.progId cfg targets → heldBy c targets ≤ (configAt c cfg).weightReserve.toNat) ∧
  ∃ targets, TargetsOf c dep.progId cfg targets ∧ heldBy c targets = (configAt c cfg).weightReserve.toNat

/-- What a target holds above the weight that waits is at most the reserve of its distributor. So when a plan has
taken force, the reserve has all that a pool gives back (the last line of `OpenPool.Allowed`). -/
def ReserveCoversCut : Prop := ∀ (dep : Deployment) (c : Chain) (cfg target : Pubkey), Reached entry dep c →
  IsRecord (c.acctOrEmpty cfg) dep.progId IncentiveConfig.size CONFIG → TargetsOf c dep.progId cfg [target] →
  let t := IncentiveTarget.readBytes (c.acctOrEmpty target).data
  reserved t.activeWeight t.pendingWeight t.pendingActivateEpoch - t.pendingWeight.toNat ≤
    (configAt c cfg).weightReserve.toNat

/-- A distributor's mint rate, the one in force and the one that waits, is never above the whole. -/
def RatesWithinWhole : Prop := ∀ (dep : Deployment) (c : Chain) (cfg : Pubkey), Reached entry dep c →
  IsRecord (c.acctOrEmpty cfg) dep.progId IncentiveConfig.size CONFIG →
  (configAt c cfg).activeMintBps.toNat ≤ FULL ∧ (configAt c cfg).pendingMintBps.toNat ≤ FULL

/-- A distributor has at most as many targets as it was started for, and never more than 1,024. -/
def TargetsWithinMax : Prop := ∀ (dep : Deployment) (c : Chain) (cfg : Pubkey), Reached entry dep c →
  IsRecord (c.acctOrEmpty cfg) dep.progId IncentiveConfig.size CONFIG →
  (configAt c cfg).targetCount.toNat ≤ (configAt c cfg).maxTargets.toNat ∧ (configAt c cfg).maxTargets.toNat ≤ 1024

/-- What a vote changes has not started for `delay - 1` whole epochs after it is applied, also if that happens in the
last slot of an epoch: so long a veto is not too late (ops 8, 10, 11; a later passed vote can take the change's place,
see Percolator/Incentives/Audit/Veto.lean). `delay` is at least 2, which `Init` checks and nothing changes. -/
def VetoInTime : Prop :=
  (∀ (dep : Deployment) (c : Chain) (cfg : Pubkey), Reached entry dep c →
    IsRecord (c.acctOrEmpty cfg) dep.progId IncentiveConfig.size CONFIG →
    2 ≤ (configAt c cfg).activationDelayEpochs.toNat) ∧
  (∀ (dep : Deployment) (d : ApplyRate) (slot : UInt64), Reached entry dep d.c → d.pid = dep.progId → d.ok →
    slot.toNat ≤ d.c.slot.toNat + (d.cfg.before.activationDelayEpochs.toNat - 1) * d.cfg.before.epochLenSlots.toNat →
    epochAt d.cfg.after slot < d.cfg.after.pendingMintActivateEpoch.toNat) ∧
  (∀ (dep : Deployment) (d : ApplyWeight) (slot : UInt64), Reached entry dep d.c → d.pid = dep.progId → d.ok →
    slot.toNat ≤ d.c.slot.toNat + (d.cfg.before.activationDelayEpochs.toNat - 1) * d.cfg.before.epochLenSlots.toNat →
    epochAt d.cfg.after slot < d.target.after.pendingActivateEpoch.toNat) ∧
  (∀ (dep : Deployment) (d : AddTarget) (slot : UInt64), Reached entry dep d.c → d.pid = dep.progId → d.ok →
    slot.toNat ≤ d.c.slot.toNat + (d.cfg.before.activationDelayEpochs.toNat - 1) * d.cfg.before.epochLenSlots.toNat →
    epochAt d.cfg.after slot < d.target.after.pendingActivateEpoch.toNat)

/-- The pools of one epoch, over all targets of a distributor, may together mint, and have together minted, at most
what the schedule gives that epoch. A voted rate lowers each pool's cap (`OpenPool.cap`); for the pools of the running
epoch together see `PastEpochAtItsRate`. With `PoolsKept` no minted amount leaves the sum. -/
def EpochWithinSchedule : Prop := ∀ (dep : Deployment) (c : Chain) (cfg : Pubkey) (epoch : UInt64)
  (pools : List Pubkey), Reached entry dep c → pools.Nodup →
  (∀ k ∈ pools, PoolIn c dep.progId k ∧ (poolAt c k).cfg = cfg ∧ (poolAt c k).epoch = epoch) →
  (pools.map fun k => (poolAt c k).epochMintCap.toNat).sum ≤ scheduled (configAt c cfg) epoch.toNat ∧
  (pools.map fun k => (poolAt c k).totalMinted.toNat).sum ≤ scheduled (configAt c cfg) epoch.toNat

/-- All claims of one epoch, over all targets of a distributor, together mint at most what the schedule gives that
epoch. -/
def ClaimsWithinSchedule : Prop := ∀ (dep : Deployment) (c₀ c' : Chain) (ds : List Claim) (cfg : Pubkey)
  (epoch : UInt64), dep.entrypoint = entry → dep.progId ≠ systemProgId →
  StartsNew dep.progId c₀ → InRow dep c₀ ds c' →
  (∀ d ∈ ds, d.ok ∧ d.cfg.key = cfg ∧ d.pool.before.epoch = epoch) →
  (ds.map Claim.payout).sum ≤ scheduled (configAt c' cfg) epoch.toNat

/-- All claims of one pool together mint at most what its total says. With `PoolsKept` and `EpochWithinSchedule`: all
payouts of an epoch together stay within its schedule. -/
def ClaimsWithinPool : Prop := ∀ (dep : Deployment) (c₀ c' : Chain) (ds : List Claim) (pool : Pubkey),
  dep.entrypoint = entry → dep.progId ≠ systemProgId → StartsNew dep.progId c₀ →
  InRow dep c₀ ds c' → (∀ d ∈ ds, d.ok ∧ d.pool.key = pool) →
  (ds.map Claim.payout).sum ≤ (poolAt c' pool).totalMinted.toNat

/-- From a reached state in epoch `e` of an active distributor, in every later state the pools of epoch `e` together
may mint, and have minted, at most what the schedule gives `e` at the rate in force in that earlier state. So no vote
changes the rate of a running epoch: this holds also while `e` runs, for the history may be empty. -/
def PastEpochAtItsRate : Prop := ∀ (dep : Deployment) (c c' : Chain) (history : List TxEntry) (cfg : Pubkey)
  (epoch : UInt64) (pools : List Pubkey),
  Reached entry dep c → HistoryPath (EntryStep dep) c history c' →
  IsRecord (c.acctOrEmpty cfg) dep.progId IncentiveConfig.size CONFIG →
  epoch.toNat = epochAt (configAt c cfg) c.slot →
  pools.Nodup →
  (∀ k ∈ pools, PoolIn c' dep.progId k ∧ (poolAt c' k).cfg = cfg ∧ (poolAt c' k).epoch = epoch) →
  let a := configAt c cfg
  let most := scheduled a epoch.toNat *
    (inForce a.activeMintBps a.pendingMintBps a.pendingMintActivateEpoch epoch.toNat).toNat / FULL
  (pools.map fun k => (poolAt c' k).epochMintCap.toNat).sum ≤ most ∧
  (pools.map fun k => (poolAt c' k).totalMinted.toNat).sum ≤ most

/-- What an active distributor was started with never changes: only the rate fields, the number of targets and the
weight held back for them do. So
`scheduled (configAt c k)` is one function for all time. -/
def ScheduleFixed : Prop := ∀ (dep : Deployment) (c c' : Chain) (history : List TxEntry) (k : Pubkey),
  Reached entry dep c → HistoryPath (EntryStep dep) c history c' →
  IsRecord (c.acctOrEmpty k) dep.progId IncentiveConfig.size CONFIG →
  let a := configAt c k
  let b := configAt c' k
  IsRecord (c'.acctOrEmpty k) dep.progId IncentiveConfig.size CONFIG ∧
  b = { a with activeMintBps := b.activeMintBps, pendingMintBps := b.pendingMintBps,
               pendingMintActivateEpoch := b.pendingMintActivateEpoch, pendingMintPropId := b.pendingMintPropId,
               targetCount := b.targetCount, weightReserve := b.weightReserve }

def TargetIn (c : Chain) (pid k : Pubkey) : Prop := IsRecord (c.acctOrEmpty k) pid IncentiveTarget.size TARGET

/-- `e` is a `VetoAdd` with `k` as its target account. -/
def VetoesTarget (k : Pubkey) (e : TxEntry) : Prop :=
  ∃ ms sg ix calls, e = .ours ms sg ix calls ∧ byteArrayRead ix 0 = 11 ∧ ms[2]?.map TxAccMeta.key = some k

/-- Only `VetoAdd` closes a target. -/
def TargetClosedOnlyByVeto : Prop := ∀ (dep : Deployment) (c c' : Chain) (history : List TxEntry) (k : Pubkey),
  Reached entry dep c → HistoryPath (EntryStep dep) c history c' → TargetIn c dep.progId k →
  (∀ e ∈ history, ¬VetoesTarget k e) → TargetIn c' dep.progId k

/-! ### A proposal is used once

A proposal is an account of the governance program that the config names. This is said for Percolator's Governance; of
another one nothing is promised. -/

/-- What `dep` sees of an instruction that is not its own: instructions of strangers, one after another. More than one
is needed because a single stranger takes no lamports from a System account and makes no account, unless it is the
System program. Of a stranger nothing is assumed beyond what Solana enforces for every program. -/
inductive Strangers (dep : Deployment) : Chain → Chain → Prop where
  | nil (c) : Strangers dep c c
  | step {c c' c'' p} (run : EntryStep dep c (.other p) c') (rest : Strangers dep c' c'') : Strangers dep c c''

/-- One instruction in a history in which this program, `inc`, and Percolator's Governance, `gov`, both run, with any
other programs. Neither of the two calls the other. -/
inductive JoinedStep (inc gov : Deployment) : Chain → TxEntry → Chain → Prop where
  | incentives {c c' ms sg data calls} (run : EntryStep inc c (.ours ms sg data calls) c')
      (forGov : Strangers gov c c') : JoinedStep inc gov c (.ours ms sg data calls) c'
  | governance {c c' ms sg data calls} (run : EntryStep gov c (.ours ms sg data calls) c')
      (forInc : Strangers inc c c') : JoinedStep inc gov c (.other gov.progId) c'
  | third {c c' p} (forInc : Strangers inc c c') (forGov : Strangers gov c c') : JoinedStep inc gov c (.other p) c'

/-- `d` is an instruction of this program that succeeded, as a step of such a history. -/
def JoinedRun {op : UInt8} {n : Nat} (inc gov : Deployment) (d : Attempt entry op n) : Prop :=
  d.pid = inc.progId ∧ JoinedStep inc gov d.c (.ours d.metas d.sg d.ix d.calls) d.committed

/-- From `c` to `c'`, an instruction puts the proposal with number `number` into force for the distributor `cfg`: a new
rate, a new weight or a new target. -/
inductive Uses (inc gov : Deployment) (cfg : Pubkey) (number : UInt64) : Chain → Chain → Prop where
  | rate (d : ApplyRate) (run : JoinedRun inc gov d) (of : d.cfg.key = cfg)
      (names : d.cfg.before.govProgram = gov.progId) (is : d.prop.before.proposalId = number) :
      Uses inc gov cfg number d.c d.committed
  | weight (d : ApplyWeight) (run : JoinedRun inc gov d) (of : d.cfg.key = cfg)
      (names : d.cfg.before.govProgram = gov.progId) (is : d.prop.before.proposalId = number) :
      Uses inc gov cfg number d.c d.committed
  | target (d : AddTarget) (run : JoinedRun inc gov d) (of : d.cfg.key = cfg)
      (names : d.cfg.before.govProgram = gov.progId) (is : d.prop.before.proposalId = number) :
      Uses inc gov cfg number d.c d.committed

/-- A distributor puts a proposal into force at most once, ever: not twice by one op or by two, also after the mark or
the target is closed, over any history of both programs and any others.

The number is enough to name a proposal: the config names one realm, and Governance gives a number only once in a realm
(`OneProposalPerNumber` in Percolator/Governance/Audit/History.lean).

A target that was added is taken back like this. While its weight has not started, the realm vetoes the proposal that
added it (Governance's `VetoProposal` marks that same proposal as vetoed). Then anyone sends `VetoAdd` with that
proposal: the target account closes and its rent goes back to who paid. A new proposal can add the same key again.
No other proposal changes the target while its weight waits (`VetoStopsAdd` below). -/
def ProposalUsedOnce : Prop := ∀ (inc gov : Deployment) (cfg : Pubkey) (number : UInt64) (c₁ c₁' c₂ c₂' : Chain)
  (between : List TxEntry), Reached entry inc c₁ → Percolator.Governance.Audit.OnChain gov c₁ →
  Uses inc gov cfg number c₁ c₁' → Uses inc gov cfg number c₂ c₂' →
  HistoryPath (JoinedStep inc gov) c₁' between c₂ → False

/-! ### What was vetoed never takes effect

A change waits until the start of an epoch. Governance's `VetoProposal` only marks the proposal. The distributor cancels
the change when it gets `VetoRate`, `VetoWeight` or `VetoAdd` (ops 8, 10, 11) for it before that start. Anyone may send
these, and both instructions fit into one transaction. A veto of Governance that nobody brings to the distributor before
the start does not stop the change.

So: a veto sent before the change starts always stops it (the three `VetoStops` sentences), and what was stopped never
takes effect (`VetoedNeverApplied`: no vetoed proposal is applied, again or for the first time).

These are for Percolator's Governance. "Before the start" means in an epoch before the one that the apply wrote down.
With `activationDelayEpochs = 1` and an apply in the last slot of an epoch there is no later slot before it. -/

/-- The record no longer names the proposal `number`: it names another one, or nothing is planned. (The realm's first
proposal has the number 0, which is also what a record names when nothing is planned.) A change that has taken force
keeps its number, so this does not count it. -/
def Dropped (number id start : UInt64) : Prop := id ≠ number ∨ (id = 0 ∧ start = 0)

/-- A proposal that was vetoed is never applied from then on: no rate, weight or new target of it. -/
def VetoedNeverApplied : Prop := ∀ (inc gov : Deployment) (cfg k : Pubkey) (c c' c'' : Chain) (between : List TxEntry),
  Reached entry inc c → Percolator.Governance.Audit.OnChain gov c →
  IsRecord (c.acctOrEmpty cfg) inc.progId IncentiveConfig.size CONFIG → (configAt c cfg).govProgram = gov.progId →
  Percolator.Governance.Audit.IsProposal c gov.progId k →
  (Percolator.Governance.Audit.proposalAt c k).realm = (configAt c cfg).govRealm →
  (Percolator.Governance.Audit.proposalAt c k).passed = 2 →
  (Percolator.Governance.Audit.proposalAt c k).actionKind ≠ Percolator.GovernanceModule.VETO →
  HistoryPath (JoinedStep inc gov) c between c' →
  ¬Uses inc gov cfg (Percolator.Governance.Audit.proposalAt c k).proposalId c' c''

/-- What each veto sentence starts from: `d₁` applied a proposal on a reached chain where both programs run, anything
ran after it, and `d` is sent to the same distributor. -/
def VetoedLater {op op' : UInt8} {n n' : Nat} (inc gov : Deployment) (d₁ : Attempt entry op n)
    (between : List TxEntry) (d : Attempt entry op' n') : Prop :=
  Reached entry inc d₁.c ∧ Percolator.Governance.Audit.OnChain gov d₁.c ∧ JoinedRun inc gov d₁ ∧
  HistoryPath (JoinedStep inc gov) d₁.committed between d.c ∧ d.pid = inc.progId

/-- A veto in time stops a new rate. `VetoRate` succeeds, unless the config no longer names the proposal: then an
earlier `VetoRate` took it out, or a later proposal replaced it, and there is nothing left to stop. -/
def VetoStopsRate : Prop := ∀ (inc gov : Deployment) (d₁ : ApplyRate) (between : List TxEntry) (d : VetoRate),
  VetoedLater inc gov d₁ between d → d₁.cfg.before.govProgram = gov.progId →
  d.cfg.key = d₁.cfg.key → d.prop.key = d₁.prop.key →
  (Percolator.Governance.Audit.proposalAt d.c d.prop.key).passed = 2 →
  epochAt d₁.cfg.before d.c.slot < (configAt d₁.committed d₁.cfg.key).pendingMintActivateEpoch.toNat →
  d.metas.length = 2 → d.ix.size = 1 → d.Distinct → d.cfg.writable →
  d.ok ∨ Dropped d₁.prop.before.proposalId (configAt d.c d₁.cfg.key).pendingMintPropId
    (configAt d.c d₁.cfg.key).pendingMintActivateEpoch

/-- The target record at the address `k`. -/
def targetNow (c : Chain) (k : Pubkey) : IncentiveTarget := IncentiveTarget.readBytes (c.acctOrEmpty k).data

/-- The same for a new weight of a target. -/
def VetoStopsWeight : Prop := ∀ (inc gov : Deployment) (d₁ : ApplyWeight) (between : List TxEntry) (d : VetoWeight),
  VetoedLater inc gov d₁ between d → d₁.cfg.before.govProgram = gov.progId →
  d.cfg.key = d₁.cfg.key → d.prop.key = d₁.prop.key →
  (Percolator.Governance.Audit.proposalAt d.c d.prop.key).passed = 2 →
  d.target.key = d₁.target.key →
  epochAt d₁.cfg.before d.c.slot < (targetNow d₁.committed d₁.target.key).pendingActivateEpoch.toNat →
  d.metas.length = 3 → d.ix.size = 1 → d.Distinct → d.cfg.writable → d.target.writable →
  d.ok ∨ Dropped d₁.prop.before.proposalId (targetNow d.c d₁.target.key).pendingPropId
    (targetNow d.c d₁.target.key).pendingActivateEpoch

/-- A veto in time stops a new target, whatever ran in between: nothing changes the target while its first weight
waits. The one exception is that it was already closed by `VetoAdd`. The rent goes to the one who paid for it. -/
def VetoStopsAdd : Prop := ∀ (inc gov : Deployment) (d₁ : AddTarget) (between : List TxEntry) (d : VetoAdd),
  VetoedLater inc gov d₁ between d → d₁.cfg.before.govProgram = gov.progId →
  d.cfg.key = d₁.cfg.key → d.prop.key = d₁.prop.key →
  (Percolator.Governance.Audit.proposalAt d.c d.prop.key).passed = 2 →
  d.target.key = d₁.target.key → d.payer.key = d₁.payer.key →
  epochAt d₁.cfg.before d.c.slot < (targetNow d₁.committed d₁.target.key).pendingActivateEpoch.toNat →
  d.metas.length = 4 → d.ix.size = 1 → d.Distinct → d.cfg.writable → d.target.writable → d.payer.writable →
  d.payer.old.lamports.toNat + d.target.old.lamports.toNat < 2 ^ 64 →
  d.ok ∨ ∃ e ∈ between, VetoesTarget d₁.target.key e

/-- No slot of a receipt is rewarded twice by a distributor, also after the checkpoint is closed and opened again:
the slots that a later submission counts begin where an earlier one ended, or later. -/
def NoSlotTwice : Prop := ∀ (dep : Deployment) (d₁ d₂ : Submit), Later dep d₁ d₂ →
  d₁.cfg.key = d₂.cfg.key → d₁.receipt.key = d₂.receipt.key → 0 < d₁.added → d₁.to ≤ d₂.from

/-- A distributor lets no checkpoint claim an epoch twice, also after it is closed and opened again. -/
def NoClaimTwice : Prop := ∀ (dep : Deployment) (d₁ d₂ : Claim), Later dep d₁ d₂ →
  d₁.cfg.key = d₂.cfg.key → d₁.chk.key = d₂.chk.key → d₁.chk.before.lastEpoch = d₂.chk.before.lastEpoch → False

/-- Nothing is submitted to a pool after a claim from it. -/
def NoSubmitAfterClaim : Prop := ∀ (dep : Deployment) (d₁ : Claim) (d₂ : Submit), Later dep d₁ d₂ →
  d₁.pool.key = d₂.pool.key → False

/-- All claims from one pool divide the same cap by the same total. -/
def SameShares : Prop := ∀ (dep : Deployment) (d₁ d₂ : Claim), Later dep d₁ d₂ → d₁.pool.key = d₂.pool.key →
  d₂.pool.before.totalScore = d₁.pool.before.totalScore ∧
  d₂.pool.before.epochMintCap = d₁.pool.before.epochMintCap

/-- No pool has minted more than its cap. -/
def PoolWithinCap : Prop := ∀ (dep : Deployment) (c : Chain) (k : Pubkey), Reached entry dep c →
  PoolIn c dep.progId k → (poolAt c k).totalMinted.toNat ≤ (poolAt c k).epochMintCap.toNat

def checkpointAt (c : Chain) (k : Pubkey) : ReceiptCheckpoint := ReceiptCheckpoint.readBytes (c.acctOrEmpty k).data

/-- Whoever scored and has not claimed is never short: at any time, what is left of a pool's cap covers the payout of
every unclaimed checkpoint of that pool, and if it has a score then the pool's total is not 0. So of what
`Claim.Allowed` asks, the pool's side is met; see `Claim.Works` for the rest. -/
def ClaimNeverShort : Prop := ∀ (dep : Deployment) (c : Chain) (pool chk : Pubkey), Reached entry dep c →
  PoolIn c dep.progId pool → IsRecord (c.acctOrEmpty chk) dep.progId ReceiptCheckpoint.size CHECKPOINT →
  let p := poolAt c pool
  let k := checkpointAt c chk
  k.cfg = p.cfg → k.target = p.target → k.lastEpoch = p.epoch → k.hasClaimed = 0 →
  p.totalMinted.toNat + k.epochScore.toNat * p.epochMintCap.toNat / p.totalScore.toNat ≤ p.epochMintCap.toNat ∧
  (0 < k.epochScore.toNat → 0 < p.totalScore.toNat ∧ 0 < p.epochMintCap.toNat ∧
    p.epochMintCap.toNat ≤ (configAt c p.cfg).terminalEpochMint.toNat)

/-- All unclaimed scores of one pool fit together: in its total, and their shares of its cap in what is left. -/
def UnclaimedScoresFit : Prop := ∀ (dep : Deployment) (c : Chain) (pool : Pubkey) (chks : List Pubkey),
  Reached entry dep c → PoolIn c dep.progId pool → chks.Nodup →
  let p := poolAt c pool
  (∀ k ∈ chks, IsRecord (c.acctOrEmpty k) dep.progId ReceiptCheckpoint.size CHECKPOINT ∧
    (checkpointAt c k).cfg = p.cfg ∧ (checkpointAt c k).target = p.target ∧
    (checkpointAt c k).lastEpoch = p.epoch ∧ (checkpointAt c k).hasClaimed = 0) →
  let scores := (chks.map fun k => (checkpointAt c k).epochScore.toNat).sum
  scores ≤ p.totalScore.toNat ∧
  p.totalMinted.toNat * p.totalScore.toNat + scores * p.epochMintCap.toNat ≤
    p.totalScore.toNat * p.epochMintCap.toNat

/-- A pool exists only once the schedule has started, is never of an epoch that has not started, and has minted
nothing before its claims open. -/
def PoolNotEarly : Prop := ∀ (dep : Deployment) (c : Chain) (pool : Pubkey), Reached entry dep c →
  PoolIn c dep.progId pool →
  let p := poolAt c pool
  let a := configAt c p.cfg
  a.genesisSlot.toNat ≤ c.slot.toNat ∧ p.epoch.toNat ≤ epochAt a c.slot ∧
    (c.slot.toNat < claimOpen a p.epoch.toNat → p.totalMinted.toNat = 0)

/-- Empty data and every first byte from 14 up are refused, whatever the accounts. -/
def UnknownRefused : Prop := ∀ (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
  (st post : SvmState), AgaveTxBounds c ms sg ix → st.mem = (serializeTx c ms sg ix pid).mem →
  ix.size = 0 ∨ 14 ≤ (byteArrayRead ix 0).toNat → entry ACC_MEM_LO st ≠ .ok () post

/-- Waiting never costs a claim: whoever has points in a pool whose epoch is over gets the payout, if the token
program accepts the mint and the destination. -/
def IncWaitClaimLiveness : Prop := ∀ (dep : Deployment) (d : Claim), Reached entry dep d.c → d.pid = dep.progId →
  d.Requested → d.mint.old.executable = false → d.dest.old.executable = false → d.TokensReady → d.ok

end Percolator.Incentives
