import Percolator.Core.Audit.Headline
import Percolator.Core.Audit.Never
import Percolator.Core.Audit.NoRug
import Percolator.Core.Audit.Exit
import Percolator.Core.Audit.InitDex
import Percolator.Core.Audit.CreateMarket
import Percolator.Core.Audit.Cranks
import Percolator.Core.Audit.PayIn
import Percolator.Core.Audit.WithdrawCollateral
import Percolator.Core.Audit.PotPayout
import Percolator.Core.Audit.Portfolio
import Percolator.Core.Audit.TradeOp11
import Percolator.Core.Audit.TradeOp23
import Percolator.Core.Audit.Takeover
import Percolator.Core.Audit.ClearPosition
import Percolator.Core.Audit.CloseThin
import Percolator.Core.Audit.Resolve
import Percolator.Core.Audit.OwnerOps
import Percolator.Core.Audit.ExactCounts
import Percolator.Core.Audit.Program

/-!
# The machine, report 2: BORROWED WORDS

For each sentence on an Audit page, which constants from a program's `Impl`/`Compiled` code its MEANING depends on,
reached WITHOUT crossing the execution barrier (`Attempt.ok`, `.after`, `.committed`, `.calls`, the program itself).

A sentence that borrows an `Impl` constant in its target says only as much as that constant happens to compute: Lean
proves the words, never that the constant means what the words claim (README: "Lean cannot check that a promise says
what you want it to say"). A sentence that reaches no `Impl`/`Compiled` constant states its claim in records, fields and
global constants alone: its meaning is pinned.

Method: expand ONLY page-level words (a constant whose name contains `.Audit.`). Framework constants (`LeanSVM.*`,
including `Attempt.ok`/`.after` — the execution barrier) and record constants (`Rec.*`) are opaque leaves and ignored.
Any used constant whose name contains `.Impl.` or `.Compiled.` is reported as a borrowed word.
-/

open Lean Meta Elab Command

namespace K0101.Machine

/-- The constants a declaration uses, in its type and its value — and, for an inductive/structure, in its
constructors' types (so the words an inductive page sentence is built from are followed too). -/
def usesOf (env : Environment) (n : Name) : Array Name :=
  match env.find? n with
  | some info =>
    info.type.getUsedConstants ++ match info with
      | .defnInfo d => d.value.getUsedConstants
      | .thmInfo t => t.value.getUsedConstants
      | .opaqueInfo o => o.value.getUsedConstants
      | .inductInfo i => Id.run do
          let mut a := #[]
          for c in i.ctors do
            if let some ci := env.find? c then a := a ++ ci.type.getUsedConstants
          return a
      | .ctorInfo c => #[c.induct]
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
    -- what the constant yields: a number/scalar, a Bool, or a Prop (a predicate) — all carry meaning, none is layout.
    let meaningful :=
      ["Scalar", "UInt64", "UInt32", "Nat", "Int", "USize", "Bool"].contains head.getString! ||
      (resultSort d.type)
    unless meaningful do return none
    -- a FUNCTION of the state computes the meaning (policy); a nullary def is a fixed literal (sentinel)
    if d.type.isForall then return some `policy else return some `sentinel
  | _ => return none
where
  /-- Does the type ultimately land in a `Sort` (i.e. return a `Prop`/predicate)? -/
  resultSort (e : Expr) : Bool :=
    match e with
    | .forallE _ _ b _ => resultSort b
    | .sort _ => true
    | _ => false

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
#borrowed Percolator.Core.Audit
