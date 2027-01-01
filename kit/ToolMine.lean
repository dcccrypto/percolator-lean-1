import Percolator
import Percolator.Core.Audit.ZPlant
import Percolator.Governance.Audit.ZPlant
/-! Which sentences of the pages speak with calculations of the program itself?

A constant is program code if its FILE is under `Impl` or `Compiled`, whatever its name is. Every other word of the
repository is followed, wherever it stands. The call itself (`entry`, `program`, `dispatch`: the files that hold the
entries) is where it stops: a sentence about a call is about the program. -/
open Lean Meta Elab Command
namespace Borrowed

def fileOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => .anonymous

def entries : List Name := [`Percolator.Core.Program, `Percolator.PropAmm, `Percolator.LimitBook, `Percolator.TestMatcher,
  `Percolator.BufferPoolsModule, `Percolator.RewardModule, `Percolator.GovernanceModule, `Percolator.IncentivesModule,
  `Percolator.OracleAdapter, `Percolator.EwmaOracle]

def isCode (m : Name) : Bool := m.components.contains `Impl || m.components.contains `Compiled

def uses (env : Environment) (n : Name) : Array Name :=
  match env.find? n with
  | some info => info.type.getUsedConstants ++ match info with
      | .defnInfo d => d.value.getUsedConstants
      | .opaqueInfo d => d.value.getUsedConstants
      | .inductInfo i => i.ctors.toArray.flatMap fun c => ((env.find? c).map (·.type.getUsedConstants)).getD #[]
      | _ => #[]
  | none => #[]

/-- The code that `n` names, through all words that are neither code nor framework. -/
partial def follow (env : Environment) (n : Name) : StateM (NameSet × NameSet) Unit := do
  if (← get).1.contains n then return
  modify fun (a, b) => (a.insert n, b)
  for u in uses env n do
    let m := fileOf env u
    if isCode m then modify fun (a, b) => (a, b.insert u)
    else if m.getRoot == `Percolator && !entries.contains m then follow env u

def last : Name → String
  | .str _ s => s
  | _ => ""

/-- Written by Lean or by the record syntax, not by the author of the program. -/
def made : List String := ["casesOn", "recOn", "rec", "noConfusion", "noConfusionType", "readBytes", "ctorIdx", "toCtorIdx"]

/-- What a constant is: a calculation (a function that is not a field, a place, a type or a proof), a fixed value, or
only the shape of data. -/
def kind (env : Environment) (n : Name) : MetaM String := do
  let some (.defnInfo d) := env.find? n | return "shape"
  if env.isProjectionFn n || n.isInternal || made.contains (last n) then return "shape"
  forallTelescopeReducing d.type fun xs r => do
    if r.isSort && !r.isProp then return "shape"
    let head := last (r.getAppFn.constName?.getD .anonymous)
    if head == "Fin" || (head.startsWith "inst") || (← isClass? d.type).isSome then return "shape"
    return if xs.isEmpty then "value" else "calculation"

def sentences (env : Environment) (under : Name) : Array Name := Id.run do
  let mut out := #[]
  for (m, data) in env.header.moduleNames.zip env.header.moduleData do
    unless under.isPrefixOf m do continue
    for n in data.constNames do
      if let some info := env.find? n then
        let word := match info with | .defnInfo _ | .inductInfo _ => true | _ => false
        if word && info.type.consumeMData == .sort .zero && !(`AtLeastThisManyAccounts).isSuffixOf n &&
          !(`ExactlyThisManyAccounts).isSuffixOf n then out := out.push n
  return out

elab "#words_of_the_program " under:ident : command => liftTermElabM do
  let env ← getEnv
  let all := sentences env under.getId
  let mut by_ : Std.HashMap Name (Array Name) := {}
  let mut plain := 0
  for s in all do
    let ((), _, code) := (follow env s).run ({}, {})
    let mut some_ := false
    for c in code do
      if (← kind env c) == "calculation" then
        some_ := true
        by_ := by_.insert c ((by_.getD c #[]).push s)
      else if (← kind env c) == "value" then by_ := by_.insert c ((by_.getD c #[]).push s)
    unless some_ do plain := plain + 1
  let mut lines : Array String := #[]
  for (c, ss) in by_.toArray.qsort (fun a b => a.2.size > b.2.size) do
    lines := lines.push s!"  {← kind env c}  {ss.size}  {c}   e.g. {ss[0]!}"
  logInfo m!"{under.getId}: {all.size} sentences, {plain} name no calculation of the program\n{"\n".intercalate lines.toList}"
end Borrowed

set_option maxHeartbeats 0
#words_of_the_program Percolator.Core.Audit
#words_of_the_program Percolator.BufferPools.Audit
#words_of_the_program Percolator.Reward.Audit
#words_of_the_program Percolator.Governance.Audit
#words_of_the_program Percolator.Incentives.Audit
#words_of_the_program Percolator.Matchers.Audit
#words_of_the_program Percolator.Oracles.Audit
#words_of_the_program Percolator.Audit
