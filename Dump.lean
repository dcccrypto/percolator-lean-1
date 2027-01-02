import LeanSVM.Compiler.LowerExtract
open Lean LeanSVM.Compiler
def main (args : List String) : IO Unit := do
  let [m, e] := args | throw (IO.userError "module entry")
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := m.toName }] {}
  match LowerExtract.extractForLower env e.toName with
  | .error x => IO.println s!"extract: {x}"
  | .ok (p, _) => for d in p.decls do
      IO.println s!"DECL {d.name} params {d.params.length}"
      if (toString d.name).contains "steps" then IO.println (repr d)
