import LeanSVM.Compiler.LowerTrace
import LeanSVM.Compiler.CertifyDriver
open Lean LeanSVM LeanSVM.Compiler LeanSVM.Compiler.LowerSource LeanSVM.Compiler.LowerCertificate LeanSVM.Compiler.LowerTrace
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.LowerEndToEnd LeanSVM.Compiler.LowerHelperABI LeanSVM.Compiler.LowerStackCell LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerABIEndToEnd

partial def showRep : VarRep → String
  | .reg r => s!"v{r}" | .boolReg r => s!"bool v{r}"
  | .joinedStep t p => s!"step(v{t}, v{p})" | .joinedPair t a b => s!"pair(v{t}, v{a}, v{b})"
  | .joinedStruct t ok e => s!"struct(v{t}, {showRep ok}, v{e})"
  | .constScalar v => s!"{v}" | .constNat n => s!"nat {n}" | .erased => "erased" | .unitAny => "unitAny"
  | .ctorTag t fs => s!"ctor{t}[{", ".intercalate (fs.map showRep)}]"

def showCode (c : MonoCode) : String := ((reprStr c).replace "LeanSVM.Compiler.LowerSource." "").replace "\n" " "

def showNode (n : LowerNode) : String :=
  let kont := match n.kont with | .direct i => s!"direct {i}" | .loop i ds => s!"loop {i} {ds}"
  s!"node {n.id} rule {repr n.rule} at {n.irLoc.helperLabel?} block {n.irLoc.blockId} stmt {n.irLoc.stmtIdx} succs {n.succs} kont {kont}\n" ++
  s!"     vars {", ".intercalate (n.varMap.map fun (v, r) => s!"{v}:{showRep r}")} jps {n.jpMap}\n     code {(showCode n.srcCode).take 330}"

def diag (env : Environment) (entry : Name) : IO Unit := do
  let .ok p := lowerEntrypoint env entry | IO.println s!"## {entry}: lowering fails"
  let .ok (m, ro) := LowerExtract.extractForLower env entry | IO.println "extract"
  match emitRaw entry p m ro with
  | .error e => IO.println s!"## {entry}: replay: {e}"
  | .ok ev =>
    let rf := LowerRegFacts.computeRegFacts p
    let nf := LowerNarrowMask.computeNarrowFacts p
    let ctx : LowerCtx := ⟨m, ro, p, ev.lowerCert⟩
    let parts := [("mono", checkMonoProgram m), ("cfg", checkProgramCFG p), ("lowered", OptimizeProofs.certifyLoweredProg p),
      ("rodata", checkRodataCert p p.rodataTables), ("root", checkRootBindingABI m ro p ev.lowerCert),
      ("links", LowerHelperABI.checkNodeLinksABI ctx), ("kinds", checkFunctionKinds p), ("nodes", checkCellNodes rf nf ctx)]
    let bad := ctx.cert.nodes.toList.filter fun n => !checkCellNode rf nf ctx n
    IO.println s!"## {entry}: {if parts.all (·.2) then "ACCEPTED" else "REJECTED by " ++ toString ((parts.filter (!·.2)).map (·.1))}, {ctx.cert.nodes.size} nodes, bad {bad.map (·.id)}"
    unless bad.isEmpty do
      for n in bad do
        IO.println s!"  BAD {showNode n}"
        for s in n.succs do if let some k := ctx.cert.nodes[s]? then IO.println s!"    succ {showNode k}"
      IO.println (formatFunc p.entry)
      for h in p.helpers do IO.println (formatFunc h)

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  searchPathRef.modify ((".lake" : System.FilePath) / "build" / "lib" / "lean" :: ·)
  let env ← importModules #[{ module := `LeanSVM.Verify.Combo }, { module := `LeanSVM.Verify.Ceil }] {}
  for a in args do diag env a.toName
