import Percolator.Matchers.Proofs.LimitExampleLinked
import Percolator.Oracles.Proofs.EwmaCrankReal
import Percolator.Oracles.Proofs.AdapterCrankReal
import Percolator.Insurance.Proofs.ReopenExample
import Percolator.Core.Impl.InitDex

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env := (← getEnv).setExporting false
  let mut items : Array (String × UInt64) := #[]
  let mut axioms : Array String := #[]
  for (n, ci) in env.constants do
    let s := n.toString
    if !s.startsWith "Percolator." then continue
    match ci with
    | .axiomInfo _ => axioms := axioms.push s
    | .thmInfo val =>
      if !Lean.isPrivateName n then
        items := items.push (s!"thm:{s}", hash val.type)
    | .defnInfo val =>
      if !Lean.isPrivateName n && s.startsWith "Percolator.Core.Impl." then
        items := items.push (s!"def:{s}", hash val.type)
    | _ => pure ()
  items := items.qsort (fun a b => a.1 < b.1)
  axioms := axioms.qsort (· < ·)
  let outPath := (← IO.getEnv "DUMP_OUT").getD "/tmp/theorems_5mods.tsv"
  let mut lines := Array.mkEmpty (items.size + 1)
  for (s, h) in items do
    lines := lines.push s!"{s}\t{h}"
  IO.FS.writeFile outPath (String.intercalate "\n" lines.toList ++ "\n")
  IO.println s!"DUMP5_OK items={items.size} percolatorAxioms={axioms.size} out={outPath}"
  if !axioms.isEmpty then
    throwError s!"PERCOLATOR_AXIOMS: {axioms}"
