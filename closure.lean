/- What `leanchecker --fresh` replays: `env.constants.map₁` of the imported module.
   Prints the modules, the replayed names, and every name that has more than one copy.
   Usage: lake env lean --run closure.lean OUTDIR MODULE... (one environment, imported in order) -/
import Lean
open Lean

def kind : ConstantInfo → String
  | .thmInfo _ => "thm" | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "induct" | .ctorInfo _ => "ctor" | .recInfo _ => "rec" | .quotInfo _ => "quot"

def proofHash (ci : ConstantInfo) : UInt64 :=
  mixHash ci.type.hash ((ci.value? (allowOpaque := true)).map (·.hash) |>.getD 0)

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let out := System.FilePath.mk args.head!
  IO.FS.createDirAll out
  let mods := args.tail!.toArray.map fun a => ({ module := a.toName } : Import)
  withImportModules mods {} fun env => do
    let names := env.header.moduleNames
    let mut copies : Std.HashMap Name (Array (Nat × UInt64 × String)) := {}
    for h : i in [0:env.header.moduleData.size] do
      let data := env.header.moduleData[i]
      for n in data.constNames, ci in data.constants do
        copies := copies.insert n ((copies.getD n #[]).push (i, proofHash ci, kind ci))
    let mut replayed : Array String := #[]
    let mut checked : Array String := #[]
    for (n, ci) in env.constants.map₁.toList do
      if !ci.isUnsafe && !ci.isPartial then
        replayed := replayed.push (toString n)
        checked := checked.push s!"{n}\t{proofHash ci}"
    let mut dups : Array String := #[]
    for (n, cs) in copies.toList do
      if cs.size > 1 then
        let same := cs.all (·.2.1 == cs[0]!.2.1)
        dups := dups.push s!"{n}\t{cs.size}\t{if same then "same" else "DIFFER"}\t{cs[0]!.2.2}\t{cs.toList.map fun c => names[c.1]!}"
    let write (f : String) (l : Array String) := IO.FS.writeFile (out / f) (String.join (l.toList.map (· ++ "\n")))
    write "modules" (names.map toString)
    write "names" replayed
    write "checked" checked
    write "dups" dups
    IO.println s!"modules={names.size} replayed={replayed.size} duplicated={dups.size} differing={(dups.filter (fun d => (d.splitOn "\tDIFFER\t").length > 1)).size}"
