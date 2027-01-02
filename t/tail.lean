
def specializeLogged : Pass where
  phase    := .base
  phaseOut := .base
  name     := `specialize
  run      := PassLog.main

def manager (m : PassManager) : PassManager :=
  { m with basePasses := m.basePasses.map fun p => if p.name == `specialize then specializeLogged else p }

unsafe def installUnsafe : IO Unit := do
  let exts ← persistentEnvExtensionsRef.get
  let mut n := 0
  let mut out := #[]
  for ext in exts do
    if ext.name == passManagerExt.name then
      n := n + 1
      let e : PersistentEnvExtension Name (Name × PassManager) (List Name × PassManager) := unsafeCast ext
      let old := e.addImportedFn
      let e := { e with addImportedFn := fun ns => do
        let (l, m) ← old ns
        return (l, manager m) }
      out := out.push (unsafeCast e)
    else
      out := out.push ext
  unless n == 1 do throw <| IO.userError s!"PassLog: pass manager found {n} times"
  persistentEnvExtensionsRef.set out

@[implemented_by installUnsafe] opaque install : IO Unit

initialize install

end PassLog
end Lean.Compiler.LCNF
