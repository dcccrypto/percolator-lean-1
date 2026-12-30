/- Dump every constant (name, kind, normalized type Expr) from all passing certificates
   listed in MANIFEST, checking that every .olean in each cert dir is imported by the
   final module and no two modules in a cert dir declare the same constant name.
   Manifest lines: DIR<TAB>MODNAME<TAB>ENTRY<TAB>SHA<TAB>OLEAN1,OLEAN2,...
   Usage: lake env lean --run dump_stmts.lean MANIFEST OUT_PREFIX -/
import Lean
open Lean

def kindOf : ConstantInfo → String
  | .thmInfo _ => "thm"
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "induct"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"
  | .quotInfo _ => "quot"

def normName (pref : String) : Name → Name
  | .anonymous => .anonymous
  | .str p s =>
    let s' := if s == pref then "CERT" else s
    .str (normName pref p) s'
  | .num p n => .num (normName pref p) n

partial def normExpr (pref : String) : Expr → Expr
  | .const n ls => .const (normName pref n) ls
  | .app f a => .app (normExpr pref f) (normExpr pref a)
  | .lam n t b bi => .lam (normName pref n) (normExpr pref t) (normExpr pref b) bi
  | .forallE n t b bi => .forallE (normName pref n) (normExpr pref t) (normExpr pref b) bi
  | .letE n t v b nd =>
    .letE (normName pref n) (normExpr pref t) (normExpr pref v) (normExpr pref b) nd
  | .mdata d e => .mdata d (normExpr pref e)
  | .proj n i e => .proj (normName pref n) i (normExpr pref e)
  | e => e

def oneLine (s : String) : String :=
  (s.replace "\n" " ").replace "\t" " "

unsafe def main (args : List String) : IO Unit := do
  let [manifestPath, outPrefix] := args
    | throw (IO.userError "usage: dump_stmts.lean MANIFEST OUT_PREFIX")
  initSearchPath (← findSysroot)
  let basePath ← searchPathRef.get
  let content ← IO.FS.readFile manifestPath
  let lines := (content.splitOn "\n").filter fun l => !l.isEmpty
  let mut thmLines : Array String := #[]
  let mut allLines : Array String := #[]
  let mut certCount : Nat := 0
  let mut totalMods : Nat := 0
  for line in lines do
    let [dirStr, modName, entry, sha, oleansStr] := line.splitOn "\t"
      | throw (IO.userError s!"bad manifest line: {line}")
    let oleans := (oleansStr.splitOn ",").filter fun s => !s.isEmpty
    certCount := certCount + 1
    searchPathRef.set (System.FilePath.mk dirStr :: basePath)
    let (certMods, cThms, cAll) ←
      withImportModules #[{ module := Name.mkSimple modName }] {} fun env => do
        let loaded : Std.HashSet String :=
          env.header.moduleNames.foldl (init := {}) fun s m => s.insert (toString m)
        for m in oleans do
          unless loaded.contains m do
            throw (IO.userError s!"unimported olean {m} in {dirStr}")
        let mut seen : Std.HashSet Name := {}
        let mut certMods : Nat := 0
        let mut cThms : Array String := #[]
        let mut cAll : Array String := #[]
        for h : i in [0:env.header.moduleData.size] do
          let mStr := toString env.header.moduleNames[i]!
          if mStr == modName || mStr.startsWith (modName ++ "_") then
            certMods := certMods + 1
            let data := env.header.moduleData[i]
            for n in data.constNames, ci in data.constants do
              if seen.contains n then
                throw (IO.userError s!"duplicate declaration {n} in {dirStr}")
              seen := seen.insert n
              let k := kindOf ci
              let nn := toString (normName modName n)
              let nt := oneLine (toString (normExpr modName ci.type))
              let row := s!"{entry}\t{sha}\t{k}\t{nn}\t{nt}"
              cAll := cAll.push row
              if k == "thm" then
                cThms := cThms.push row
        return (certMods, cThms, cAll)
    totalMods := totalMods + certMods
    thmLines := thmLines ++ cThms
    allLines := allLines ++ cAll
  let writeLines (p : String) (arr : Array String) : IO Unit := do
    let sorted := arr.qsort (· < ·)
    IO.FS.writeFile p (String.join (sorted.toList.map (· ++ "\n")))
  writeLines (outPrefix ++ ".thms") thmLines
  writeLines (outPrefix ++ ".all") allLines
  IO.println s!"certs={certCount} cert_modules={totalMods} thms={thmLines.size} all_decls={allLines.size}"
