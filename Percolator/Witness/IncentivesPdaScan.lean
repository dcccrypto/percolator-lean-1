import Percolator.Incentives.Audit.Incentives

/-!
Which constants does each Incentives promise STATEMENT mention? Follows definitions inside
`Percolator.Incentives.Audit` only; the execution wrappers (`runInc`, `incOk`, `incRejects`,
`incDispatchWith`) are stop points, so the handler body (where the PDA checks live) is not entered.
Prints, per promise, the PDA / seed related names reached (expected: none) and the number of
distinct `Percolator.IncentivesModule.*` names the statement mentions.
-/
open Lean

namespace Percolator.Witness.IncentivesScan

def stops : List Name :=
  [`Percolator.Incentives.Audit.runInc, `Percolator.Incentives.Audit.incOk,
   `Percolator.Incentives.Audit.incRejects, `Percolator.Incentives.Audit.incDispatchWith]

def isInternal (u : Name) : Bool :=
  (`Percolator.Incentives.Audit).isPrefixOf u && !stops.contains u

partial def go (env : Environment) (todo : List Name) (seen ext : NameSet) : NameSet × NameSet :=
  match todo with
  | [] => (seen, ext)
  | n :: rest =>
    if seen.contains n then go env rest seen ext else
    match env.find? n with
    | none => go env rest seen ext
    | some ci =>
      let seen := seen.insert n
      let used := ci.type.getUsedConstants ++
        (match ci.value? with | some v => v.getUsedConstants | none => #[])
      let (todo', ext') := used.foldl (fun (t, e) u =>
        if isInternal u then (u :: t, e) else (t, e.insert u)) (rest, ext)
      go env todo' seen ext'

def pdaLike (n : Name) : Bool :=
  let s := n.toString
  ["Pda", "pda", "TAG_INC", "Seed", "seed", "findProgram", "createProgram", "sha256", "Sha256"].any
    fun p => (s.splitOn p).length > 1

def report (n : Name) : CoreM Unit := do
  let env ← getEnv
  let (_, ext) := go env [n] {} {}
  let names := ext.toList
  let hits := names.filter pdaLike
  let mod := names.filter fun m => (`Percolator.IncentivesModule).isPrefixOf m
  IO.println s!"{n}: PDA/seed-like names reached = {hits}; Percolator.IncentivesModule names mentioned = {mod.length}"

#eval show CoreM Unit from do
  for n in [`Percolator.Incentives.Audit.Op0InitIncentives, `Percolator.Incentives.Audit.Op1InitEpochPool,
            `Percolator.Incentives.Audit.Op2SubmitReceipt, `Percolator.Incentives.Audit.Op3ClaimEpoch,
            `Percolator.Incentives.Audit.Op4ApplyGovProposal] do
    report n

-- sanity: the scan does see names the statements do use (e.g. field readers)
#eval show CoreM Unit from do
  let env ← getEnv
  let (_, ext) := go env [`Percolator.Incentives.Audit.Op2SubmitReceipt] {} {}
  IO.println s!"sample of mentioned IncentivesModule names (Op2): {(ext.toList.filter fun m => (`Percolator.IncentivesModule).isPrefixOf m).take 12}"

-- positive control: a statement that does mention a seed tag is reported
def pdaProbe : Prop := Percolator.IncentivesModule.TAG_INC_CHK = 0

#eval show CoreM Unit from report `Percolator.Witness.IncentivesScan.pdaProbe

end Percolator.Witness.IncentivesScan
