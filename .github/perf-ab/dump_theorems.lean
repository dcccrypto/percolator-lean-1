import Percolator

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env := (← getEnv).setExporting false
  let mut pubThms : Array (String × UInt64) := #[]
  let mut axioms : Array String := #[]
  for (n, ci) in env.constants do
    match ci with
    | .axiomInfo _ =>
      let s := n.toString
      if s.startsWith "Percolator." then
        axioms := axioms.push s
    | .thmInfo val =>
      if !Lean.isPrivateName n then
        let s := n.toString
        if s.startsWith "Percolator." then
          pubThms := pubThms.push (s, hash val.type)
    | _ => pure ()
  pubThms := pubThms.qsort (fun a b => a.1 < b.1)
  axioms := axioms.qsort (· < ·)
  let outPath := (← IO.getEnv "DUMP_OUT").getD "/tmp/theorems.tsv"
  let mut lines := Array.mkEmpty (pubThms.size + 1)
  for (s, h) in pubThms do
    lines := lines.push s!"{s}\t{h}"
  IO.FS.writeFile outPath (String.intercalate "\n" lines.toList ++ "\n")
  IO.println s!"DUMP_OK pubThms={pubThms.size} percolatorAxioms={axioms.size} out={outPath}"
  if !axioms.isEmpty then
    IO.println s!"PERCOLATOR_AXIOMS: {axioms}"
