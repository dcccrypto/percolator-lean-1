/-
The proofs that `leanchecker --fresh` never sees (`lean-svm#289`), one target per run.

`leanchecker --fresh` replays the merged environment, which has one entry per name. Importing merges two
theorems of one name and statement without a word, so one of the two proofs is dropped. Lean's own libraries
have many such names (equation and congruence lemmas made wherever they are first used).

This reads every copy from the data of its own module and gives each proof of a name with several copies to the
kernel, under a fresh name, in the imported environment. Run it only after `leanchecker --fresh` on the same
target has passed: that is what checks the constants these proofs use. An axiom under the name of a theorem
is refused, and so are two axioms under one name other than the three standard ones.
-/
import Lean

open Lean

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quotient"

def main (args : List String) : IO UInt32 := do
  let [target] := args | throw <| IO.userError "usage: check_copies.lean MODULE"
  initSearchPath (← findSysroot)
  -- Fails if a module of the closure cannot be read.
  let env ← importModules #[{ module := target.toName }] {}
  let modules := env.header.moduleNames
  let data := env.header.moduleData
  if data.isEmpty || data.size != modules.size then
    throw <| IO.userError s!"{target}: {modules.size} modules, data of {data.size}"
  let mut copies : Std.HashMap Name (Array (Name × ConstantInfo)) := {}
  for d in data, m in modules do
    if d.constNames.size != d.constants.size then
      throw <| IO.userError s!"{m}: {d.constNames.size} names for {d.constants.size} constants"
    for n in d.constNames, c in d.constants do
      if n != c.name then
        throw <| IO.userError s!"{m}: {c.name} is listed as {n}"
      copies := copies.alter n fun found => some ((found.getD #[]).push (m, c))
  let mut checked := 0
  let mut refused := 0
  for (n, found) in copies do
    if found.size < 2 then continue
    if found.all (·.2 matches .axiomInfo _) && standardAxioms.contains n then continue
    if !found.all (·.2 matches .thmInfo _) then
      refused := refused + 1
      IO.eprintln s!"{n}: {", ".intercalate (found.toList.map fun (m, c) => s!"{kindOf c} in {m}")}"
      continue
    for (m, c) in found do
      let .thmInfo proof := c | continue
      checked := checked + 1
      let copy := { proof with name := .str n s!"_copy{checked}", all := [] }
      if let .error e := env.toKernelEnv.addDeclCore 0 0 (.thmDecl copy) none then
        refused := refused + 1
        IO.eprintln s!"{n}: the kernel refuses the proof in {m}:\n{← (e.toMessageData {}).toString}"
  IO.println s!"{target}: {modules.size} modules, {checked} proofs of names with several copies, {refused} refused"
  return if refused == 0 then 0 else 1
