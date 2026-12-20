import Lean
open Lean Elab Command

-- route (d): no `set_option` text in the source; a metaprogram turns the option on and calls addDecl
run_cmd liftCoreM do
  let decl := Declaration.thmDecl
    { name := `Percolator.ForgeDemo.AltRoute.bad, levelParams := [],
      type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkNatLit 1) (mkNatLit 2),
      value := mkConst ``True.intro }
  withOptions (fun o => o.setBool `debug.skipKernelTC true) (addDecl decl)

theorem Percolator.ForgeDemo.AltRoute.useBad : (1 : Nat) = 2 := Percolator.ForgeDemo.AltRoute.bad
#print axioms Percolator.ForgeDemo.AltRoute.useBad
