import Lean
import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Compiler.DataLenBoundsCertify

open Lean
open LeanSVM
open LeanSVM.Compiler
open LeanSVM.Compiler.ProgramRefinement
open LeanSVM.Compiler.OptimizeProofs
open LeanSVM.Compiler.LowerABIEndToEnd
open LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerCertificate
open LeanSVM.Compiler.LowerHelperABI
open LeanSVM.Compiler.LowerRegFacts
open LeanSVM.Compiler.LowerNarrowMask

private def parseName (s : String) : Name :=
  s.splitOn "." |>.foldl (fun acc part => Name.str acc part) Name.anonymous

private def readProcKb (field : String) : IO Nat := do
  try
    let s ← IO.FS.readFile "/proc/self/status"
    for line in s.splitOn "\n" do
      if line.startsWith field then
        let toks := line.splitOn " " |>.filter (fun t => !t.isEmpty)
        for t in toks do
          if let some n := t.toNat? then
            return n
    return 0
  catch _ => return 0

private def reportPhase (label : String) (t0 : Nat) (info : String := "") : IO Unit := do
  let t1 ← IO.monoMsNow
  let rss ← readProcKb "VmRSS:"
  let hwm ← readProcKb "VmHWM:"
  IO.println s!"PHASE\t{label}\t{t1 - t0}\t{rss / 1024}\t{hwm / 1024}\t{info}"
  (← IO.getStdout).flush

def main (args : List String) : IO UInt32 := do
  let [modStr, declStr] := args
    | do IO.eprintln "usage: certify-profile <Module> <Decl>"; return 1
  IO.println "TAG\tphase\twall_ms\trss_mb\thwm_mb\tinfo"

  let tTotal0 ← IO.monoMsNow

  let t0 ← IO.monoMsNow
  initSearchPath (← findSysroot)
  let sp ← searchPathRef.get
  searchPathRef.set ((".lake/build/lib/lean" : System.FilePath) :: sp)
  let env ← importModules #[{ module := parseName modStr }] {}
  reportPhase "01_importModules" t0 modStr

  let declName := parseName declStr

  let t0 ← IO.monoMsNow
  let prog ← match lowerEntrypoint env declName with
    | .ok p => pure p
    | .error e => IO.eprintln s!"lowerEntrypoint error: {e}"; return 1
  reportPhase "02_lowerEntrypoint" t0 s!"helpers={prog.helpers.size} rodata={prog.rodata.size}"

  let t0 ← IO.monoMsNow
  let priv := prog.privateCopy
  reportPhase "03_privateCopy" t0 s!"helpers={priv.helpers.size}"

  let t0 ← IO.monoMsNow
  let cgErr := checkCallGraph priv
  reportPhase "04a_checkCallGraph" t0 s!"ok={cgErr.isNone}"

  let t0 ← IO.monoMsNow
  let spillErr := validateTraceSpillSafe priv
  reportPhase "04b_validateTraceSpillSafe" t0 s!"ok={spillErr.isNone}"

  let t0 ← IO.monoMsNow
  let lowerOk := certifyLoweredProg prog
  reportPhase "05_certifyLoweredProg" t0 s!"ok={lowerOk}"

  let t0 ← IO.monoMsNow
  let (optProg, optCert) := optimizeProgramWithCert prog
  let optSteps := optCert.entryTrace.length + optCert.helperTraces.foldl (fun a tr => a + tr.length) 0
  reportPhase "06_optimizeProgramWithCert" t0 s!"steps={optSteps} optHelpers={optProg.helpers.size}"

  let t0 ← IO.monoMsNow
  let optOk := validateOptProgram prog optProg optCert
  reportPhase "07_validateOptProgram" t0 s!"ok={optOk}"

  let t0 ← IO.monoMsNow
  let cfgOk := checkProgramCFG optProg
  reportPhase "08a_checkProgramCFG" t0 s!"ok={cfgOk}"

  let t0 ← IO.monoMsNow
  let entryCert := buildFuncCert optProg.entry
  let helperCerts := optProg.helpers.toList.map buildFuncCert
  reportPhase "08b_buildFuncCert" t0 s!"helpers={helperCerts.length}"

  let t0 ← IO.monoMsNow
  let refOk := validateProgramRefinement optProg entryCert helperCerts
  reportPhase "08c_validateProgramRefinement" t0 s!"ok={refOk}"

  let t0 ← IO.monoMsNow
  let mut allInsns := generateFuncCodeWithAlloc optProg.entry entryCert.alloc
  let mut maxStack := entryCert.alloc.totalStackBytes
  let mut totalSpills := entryCert.alloc.spillCount
  for (hc, hf) in List.zip helperCerts optProg.helpers.toList do
    allInsns := allInsns ++ generateFuncCodeWithAlloc hf hc.alloc
    maxStack := max maxStack hc.alloc.totalStackBytes
    totalSpills := totalSpills + hc.alloc.spillCount
  reportPhase "09a_codegen" t0 s!"insns={allInsns.size} spills={totalSpills} maxStack={maxStack}"

  let t0 ← IO.monoMsNow
  let sbpfOk := match validateSbpfProgram declName.toString allInsns optProg.rodata.size with
    | .ok _ => true | .error _ => false
  let (elfBytes, textBytes) ← match SBPF.emitElf allInsns optProg.rodata with
    | .error e => IO.eprintln s!"emitElf error: {e}"; return 1
    | .ok (eb, _) =>
      match SBPF.assemble allInsns (if optProg.rodata.size > 0 then 8 else 0) optProg.rodata.size with
      | .error e => IO.eprintln s!"assemble error: {e}"; return 1
      | .ok txt => pure (eb, txt)
  let roOk := match verifyCertifiedRodata elfBytes textBytes.bytes optProg prog.rodataTables with
    | .ok _ => true | .error _ => false
  reportPhase "09b_emitElf_assemble_rodata" t0 s!"sbpf={sbpfOk} ro={roOk} elf={elfBytes.size}"

  let t0 ← IO.monoMsNow
  let closureNames ← match LowerExtract.extractClosure env declName (LowerExtract.closureBudget env) with
    | .ok ns => pure ns
    | .error e => IO.eprintln s!"extractClosure error: {e}"; return 1
  reportPhase "10a_extractClosure" t0 s!"names={closureNames.length}"

  let t0 ← IO.monoMsNow
  let (m, ro) ← match LowerExtract.extractForLower env declName with
    | .ok pair => pure pair
    | .error e => IO.eprintln s!"extractForLower error: {e}"; return 1
  reportPhase "10b_extractForLower" t0 s!"decls={m.decls.length}"

  let t0 ← IO.monoMsNow
  let rf := computeRegFacts prog
  reportPhase "11a_computeRegFacts" t0 s!"funcs={rf.length}"

  let t0 ← IO.monoMsNow
  let nf := computeNarrowFacts prog
  reportPhase "11b_computeNarrowFacts" t0 s!"funcs={nf.length}"

  let t0 ← IO.monoMsNow
  let ev ← match LowerTrace.emitRawWith rf nf declName prog m ro with
    | .ok e => pure e
    | .error err => IO.eprintln s!"emitRawWith error: {err}"; return 1
  let pref := LowerTrace.prefersCursorScratch ev
  let hasAlloc := certHasStackAlloc ev.lowerCert
  reportPhase "11c_LowerTrace_emitRawWith" t0 s!"nodes={ev.lowerCert.nodes.size} prefersCursor={pref} hasStackAlloc={hasAlloc}"

  let t0 ← IO.monoMsNow
  let rfOk := checkRegFacts prog rf
  reportPhase "12c_checkRegFacts" t0 s!"ok={rfOk}"

  let t0 ← IO.monoMsNow
  let nfOk := nf.isEmpty || checkNarrowFacts prog nf
  reportPhase "12d_checkNarrowFacts" t0 s!"ok={nfOk}"

  let ctx : LowerCtx := ⟨ev.monoProg, ev.rodata, prog, ev.lowerCert⟩

  let t0 ← IO.monoMsNow
  let outs := helperOutSummaries prog nf
  reportPhase "12e_helperOutSummaries" t0 s!"outs={outs.length}"

  let t0 ← IO.monoMsNow
  let tbl := buildABITables ctx
  reportPhase "12f_buildABITables" t0 ""

  let t0 ← IO.monoMsNow
  let hdrOk := checkMonoProgram ctx.source && checkProgramCFG ctx.target &&
    OptimizeProofs.certifyLoweredProg ctx.target &&
    checkRodataCert ctx.target ctx.target.rodataTables &&
    checkFunctionKinds ctx.target &&
    checkRootBindingABI ctx.source ctx.rodata ctx.target ctx.cert
  reportPhase "12g_abiHeaderChecks" t0 s!"ok={hdrOk}"

  let t0 ← IO.monoMsNow
  let linksOk := checkNodeLinksABI ctx
  reportPhase "12h_checkNodeLinksABI" t0 s!"ok={linksOk}"

  let t0 ← IO.monoMsNow
  let nodesOk := ctx.cert.nodes.toList.all (checkCursorScratchNodeCertWithTbl tbl outs rf nf ctx)
  reportPhase "12i_checkCursorScratchNodes" t0 s!"ok={nodesOk} nodes={ctx.cert.nodes.size}"

  let t0 ← IO.monoMsNow
  let machOk := ProgramEndToEnd.validateMachineProgram optProg entryCert helperCerts
  reportPhase "13_validateMachineProgram" t0 s!"ok={machOk}"

  let res : CertifiedCompileResult := {
    entryName := declName.toString
    elfBytes := elfBytes
    insns := allInsns
    insnCount := textBytes.insnCount
    textBytes := textBytes.bytes.size
    rodataBytes := optProg.rodata.size
    stackBytes := maxStack
    spillCount := totalSpills
    helperCount := optProg.helpers.size
    heapBytes := 0
    elfSize := elfBytes.size
    rawIrDump := ""
    optIrDump := ""
    asmDump := ""
    rawProg := prog
    optProg := optProg
    optCert := optCert
    entryCert := entryCert
    helperCerts := helperCerts
    prePeepholeInsns := allInsns
    prePeepholeElf := elfBytes
    lowerValid := lowerOk
    optValid := optOk
    optStepsCount := optSteps
    refinementValid := refOk
    lowerEvidence? := some { ev with cursorScratch := pref }
    translationValid := true
  }

  let t0 ← IO.monoMsNow
  let imgOk := CertifiedElf.checkCertifiedImage res
  reportPhase "14_checkCertifiedImage" t0 s!"ok={imgOk}"

  let t0 ← IO.monoMsNow
  let rbStatus := DataLenBounds.readBoundsStatus optProg
  reportPhase "15_readBoundsStatus" t0 rbStatus

  reportPhase "TOTAL_SEQUENTIAL" tTotal0 ""
  return 0
