import Percolator.Core.Program
import Percolator.PropAmm
import Percolator.OracleAdapter
import Percolator.RewardModule
import Percolator.BufferPoolsModule
import Percolator.LimitBook
import Percolator.EwmaOracle
import Percolator.GovernanceModule
import Percolator.IncentivesModule
import Lean.Util.ForEachExpr
open Lean

/-- A named number. -/
def isWord (env : Environment) (n : Name) : Bool :=
  match env.find? n with
  | some ci => [``UInt8, ``UInt16, ``UInt32, ``UInt64, ``Nat].any ci.type.isConstOf
  | none => false

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let found ← IO.mkRef (#[] : Array (Name × Name))
  for (name, ci) in env.constants.toList do
    let some value := ci.value? | continue
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless mod.getRoot == `Percolator do continue
    value.forEach fun e => do
      let pair := if e.isAppOfArity ``ite 5 || e.isAppOfArity ``dite 5 then some (e.getArg! 1, e.getArg! 2)
        else if e.isAppOfArity ``Decidable.decide 2 then some (e.getArg! 0, e.getArg! 1) else none
      let some (cond, inst) := pair | return
      let inCond := cond.getUsedConstants
      for c in inst.getUsedConstants do
        if !inCond.contains c && isWord env c then found.modify (·.push (name, c))
  let all ← found.get
  let defs := all.foldl (fun (s : NameSet) p => s.insert p.1) {}
  IO.println s!"PROBE286 leftovers: {all.size} in {defs.toList.length} definitions"
  for p in all.toList.take 6 do IO.println s!"PROBE286   {p.1} still names {p.2}"
