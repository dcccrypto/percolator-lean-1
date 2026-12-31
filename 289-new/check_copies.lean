/- `leanchecker --fresh` replays one declaration per name. Two modules that do not import each other can hold
   a theorem of the same name (the import compares the statements, not the proofs), so the replay passes over
   all proofs of it but one. This gives each of the others to the kernel. The kernel sees the name declared by
   then, so a proof that uses its own name, through any declaration, is refused first. `check-kernel.sh` runs
   this on the module that it replayed. -/
import Lean
open Lean

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  withImportModules #[{ module := args.head!.toName }] {} fun env => do
    let mut others : Array (Name × TheoremVal) := #[]
    let mut alsoUses : Std.HashMap Name (Array Name) := {}
    for data in env.header.moduleData, mod in env.header.moduleNames do
      for n in data.constNames, ci in data.constants do
        let .thmInfo t := ci | continue
        if let some (.thmInfo won) := env.constants.map₁[n]? then
          if t.value == won.value then continue
        others := others.push (mod, { t with name := n })
        alsoUses := alsoUses.insert n (alsoUses.getD n #[] ++ t.value.getUsedConstants)
    for (mod, t) in others do
      let mut todo := t.value.getUsedConstants
      let mut seen : NameSet := {}
      while !todo.isEmpty do
        let c := todo.back!
        todo := todo.pop
        if c == t.name then throw <| .userError s!"the proof of {t.name} in {mod} uses {t.name}"
        if seen.contains c then continue
        seen := seen.insert c
        todo := todo ++ alsoUses.getD c #[]
        if let some ci := env.constants.map₁[c]? then
          for d in ci.getUsedConstantsAsSet do todo := todo.push d
      if let .error e := env.toKernelEnv.addDeclCore 0 0 (.thmDecl { t with name := t.name ++ `copy }) none then
        throw <| .userError s!"kernel rejects {t.name} of {mod}: {← (e.toMessageData {}).toString}"
    IO.println s!"{others.size} other proofs of theorem names checked"
