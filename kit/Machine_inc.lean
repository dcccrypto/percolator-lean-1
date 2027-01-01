import Percolator.Incentives.Audit.AddFirst
import Percolator.Incentives.Audit.AddTarget
import Percolator.Incentives.Audit.ApplyRate
import Percolator.Incentives.Audit.ApplyWeight
import Percolator.Incentives.Audit.Calls
import Percolator.Incentives.Audit.Claim
import Percolator.Incentives.Audit.CloseApplied
import Percolator.Incentives.Audit.CloseCheckpoint
import Percolator.Incentives.Audit.Example
import Percolator.Incentives.Audit.History
import Percolator.Incentives.Audit.Init
import Percolator.Incentives.Audit.OpenCheckpoint
import Percolator.Incentives.Audit.OpenPool
import Percolator.Incentives.Audit.Submit
import Percolator.Incentives.Audit.Veto
import Percolator.Incentives.Audit.Vocabulary
import Percolator.Governance.Audit.Close
import Percolator.Governance.Audit.Decide
import Percolator.Governance.Audit.Governance
import Percolator.Governance.Audit.History
import Percolator.Governance.Audit.Lock
import Percolator.Governance.Audit.OpenRealm
import Percolator.Governance.Audit.Propose
import Percolator.Governance.Audit.Vote

open Lean Meta Elab Command

namespace K0101.Machine

/-- The constants a declaration uses, in its type and its value. -/
def usesOf (env : Environment) (n : Name) : Array Name :=
  match env.find? n with
  | some info =>
    info.type.getUsedConstants ++ match info with
      | .defnInfo d => d.value.getUsedConstants
      | .thmInfo t => t.value.getUsedConstants
      | .opaqueInfo o => o.value.getUsedConstants
      | _ => #[]
  | none => #[]

def isPageWord (n : Name) : Bool := n.components.contains `Audit
def isImplConst (n : Name) : Bool := n.components.contains `Impl || n.components.contains `Compiled

/-- Borrowed `Impl`/`Compiled` constants reachable from `n`, expanding only page words. -/
partial def borrowed (env : Environment) (seen : NameSet) (n : Name) : StateM NameSet Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  for u in usesOf env n do
    if isImplConst u then
      modify (·.insert u)
    else if isPageWord u && !seen.contains u then
      -- only recurse through page words, and guard the page word itself against loops via `seen`
      borrowed env (seen.insert n) u

/-- His own rule (`scripts/AxiomAudit.lean`): a `Prop` def/inductive without parameters on an Audit page is a sentence. -/
def sentences (env : Environment) (under : Name) : Array Name := Id.run do
  let mut out := #[]
  for (module, data) in env.header.moduleNames.zip env.header.moduleData do
    unless under.isPrefixOf module do continue
    for nm in data.constNames do
      let some info := env.find? nm | continue
      let isDef := match info with | .defnInfo _ | .inductInfo _ => true | _ => false
      if isDef && info.type.consumeMData == .sort .zero then
        out := out.push nm
  return out

/-- The head symbol of a type, walking through foralls: the kind of thing a constant ultimately yields. -/
partial def resultHead (e : Expr) : Name :=
  match e with
  | .forallE _ _ b _ => resultHead b
  | _ => e.getAppFn.constName?.getD `_

/-- A borrowed `Impl`/`Compiled` constant is POLICY (its value is computed, the sentence's meaning leans on it) rather
than LAYOUT (an account index, a count, a structure field that only says WHERE to read) when: it is a plain `def`
(not a projection, not an inductive/structure), it is not named `count`, and what it yields is a number or scalar
(`Scalar`, `UInt64`, `UInt32`, `Nat`, `Int`) — i.e. an amount, threshold or formula. -/
def classify (env : Environment) (n : Name) : Option Name := Id.run do
  if n.getString! == "count" then return none
  let some info := env.find? n | return none
  match info with
  | .defnInfo d =>
    if env.isProjectionFn n then return none
    let head := resultHead d.type
    unless ["Scalar", "UInt64", "UInt32", "Nat", "Int", "USize"].contains head.getString! do return none
    -- a FUNCTION of the state computes the meaning (policy); a nullary def is a fixed literal (sentinel)
    if d.type.isForall then return some `policy else return some `sentinel
  | _ => return none

elab "#borrowed " under:ident : command => liftTermElabM do
  let env ← getEnv
  let all := sentences env under.getId
  -- constant-centric: for each borrowed Impl const, how many sentences reach it.
  let mut uses : Std.HashMap Name Nat := {}
  let mut pinned := 0
  for s in all do
    let ((), found) := (borrowed env {} s).run {}
    let impl := found.toList.filter isImplConst
    if impl.isEmpty then pinned := pinned + 1
    for c in impl do uses := uses.insert c ((uses.getD c 0) + 1)
  let mut policy : Array (Name × Nat) := #[]
  let mut sentinel : Array (Name × Nat) := #[]
  let mut layout : Array (Name × Nat) := #[]
  for (c, k) in uses.toList do
    match classify env c with
    | some `policy => policy := policy.push (c, k)
    | some _ => sentinel := sentinel.push (c, k)
    | none => layout := layout.push (c, k)
  let policyS := policy.qsort (fun a b => a.2 > b.2)
  let sentinelS := sentinel.qsort (fun a b => a.2 > b.2)
  logInfo m!"{all.size} sentences: {pinned} pinned (records/fields/constants only); {all.size - pinned} borrow from Impl/Compiled."
  logInfo m!"--- POLICY borrows: a FUNCTION of the state computes the amount/threshold the sentences' meaning leans on. {policyS.size} such."
  for (c, k) in policyS do logInfo m!"  {k} sentences:  {c}"
  logInfo m!"--- SENTINEL borrows: a nullary Impl literal (check it is a fixed value). {sentinelS.size} such."
  for (c, k) in sentinelS do logInfo m!"  {k} sentences:  {c}"
  logInfo m!"--- LAYOUT borrows (account index / structure field / count — WHERE to read, not WHAT it means): {layout.size} constants (suppressed)"

end K0101.Machine


set_option maxHeartbeats 0 in
#borrowed Percolator.Incentives.Audit
set_option maxHeartbeats 0 in
#borrowed Percolator.Governance.Audit
