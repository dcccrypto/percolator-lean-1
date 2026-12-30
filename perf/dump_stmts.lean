/- Dump every constant (entry, sha, kind, normalized name, 128-bit structural hash of normalized
   type Expr) from all passing certificates listed in MANIFEST, checking that every .olean in each
   cert dir is imported by the final module and no two modules in a cert dir declare the same name.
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

abbrev H128 := UInt64 × UInt64

@[inline] def mix2 (a b : H128) : H128 :=
  (mixHash a.1 b.1, mixHash (a.2 * 0x9e3779b97f4a7c15 + 1) (b.2 + 0xbf58476d1ce4e5b9))

@[inline] def tag2 (t : UInt64) : H128 :=
  (t, t * 0x94d049bb133111eb + 7)

def hashName (n : Name) : H128 :=
  (n.hash, hash (toString n))

def hashLevels (ls : List Level) : H128 :=
  ls.foldl (fun acc l => mix2 acc (l.hash, hash (toString l))) (tag2 100)

def hashBI : BinderInfo → UInt64
  | .default => 1
  | .implicit => 2
  | .strictImplicit => 3
  | .instImplicit => 4

def hashLit : Literal → H128
  | .natVal n => mix2 (tag2 201) (hash n, hash (n + 1))
  | .strVal s => mix2 (tag2 202) (hash s, hash (s ++ "!"))

partial def normExprHash (pref : String) (e : Expr) : StateM (Std.HashMap Expr H128) H128 := do
  if let some h := (← get)[e]? then
    return h
  let h ← match e with
    | .bvar i => pure (mix2 (tag2 1) (hash i, hash (i + 3)))
    | .fvar id => pure (mix2 (tag2 2) (hashName (normName pref id.name)))
    | .mvar id => pure (mix2 (tag2 3) (hashName (normName pref id.name)))
    | .sort l => pure (mix2 (tag2 4) (l.hash, hash (toString l)))
    | .const n ls => pure (mix2 (tag2 5) (mix2 (hashName (normName pref n)) (hashLevels ls)))
    | .app f a =>
      let hf ← normExprHash pref f
      let ha ← normExprHash pref a
      pure (mix2 (tag2 6) (mix2 hf ha))
    | .lam n t b bi =>
      let ht ← normExprHash pref t
      let hb ← normExprHash pref b
      pure (mix2 (tag2 7) (mix2 (hashName (normName pref n)) (mix2 ht (mix2 hb (tag2 (hashBI bi))))))
    | .forallE n t b bi =>
      let ht ← normExprHash pref t
      let hb ← normExprHash pref b
      pure (mix2 (tag2 8) (mix2 (hashName (normName pref n)) (mix2 ht (mix2 hb (tag2 (hashBI bi))))))
    | .letE n t v b nd =>
      let ht ← normExprHash pref t
      let hv ← normExprHash pref v
      let hb ← normExprHash pref b
      pure (mix2 (tag2 9) (mix2 (hashName (normName pref n))
        (mix2 ht (mix2 hv (mix2 hb (tag2 (if nd then 1 else 0)))))))
    | .lit l => pure (mix2 (tag2 10) (hashLit l))
    | .mdata _ inner =>
      let hi ← normExprHash pref inner
      pure (mix2 (tag2 11) hi)
    | .proj n i s =>
      let hs ← normExprHash pref s
      pure (mix2 (tag2 12) (mix2 (hashName (normName pref n)) (mix2 (tag2 i.toUInt64) hs)))
  modify (·.insert e h)
  return h

unsafe def main (args : List String) : IO Unit := do
  let [manifestPath, outPrefix] := args
    | throw (IO.userError "usage: dump_stmts.lean MANIFEST OUT_PREFIX")
  initSearchPath (← findSysroot)
  let basePath ← searchPathRef.get
  let content ← IO.FS.readFile manifestPath
  let lines := (content.splitOn "\n").filter fun l => !l.isEmpty
  let hThms ← IO.FS.Handle.mk (outPrefix ++ ".thms") .write
  let hAll ← IO.FS.Handle.mk (outPrefix ++ ".all") .write
  let mut certCount : Nat := 0
  let mut totalMods : Nat := 0
  let mut totalThms : Nat := 0
  let mut totalAll : Nat := 0
  for line in lines do
    let [dirStr, modName, entry, sha, oleansStr] := line.splitOn "\t"
      | throw (IO.userError s!"bad manifest line: {line}")
    let oleans := (oleansStr.splitOn ",").filter fun s => !s.isEmpty
    certCount := certCount + 1
    searchPathRef.set (System.FilePath.mk dirStr :: basePath)
    let (certMods, nThms, nAll) ←
      withImportModules #[{ module := Name.mkSimple modName }] {} fun env => do
        let loaded : Std.HashSet String :=
          env.header.moduleNames.foldl (init := {}) fun s m => s.insert (toString m)
        for m in oleans do
          unless loaded.contains m do
            throw (IO.userError s!"unimported olean {m} in {dirStr}")
        let mut seen : Std.HashSet Name := {}
        let mut cache : Std.HashMap Expr H128 := {}
        let mut certMods : Nat := 0
        let mut nThms : Nat := 0
        let mut nAll : Nat := 0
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
              let (th, cache') := (normExprHash modName ci.type).run cache
              cache := cache'
              let row := s!"{entry}\t{sha}\t{k}\t{nn}\t{th.1}:{th.2}"
              hAll.putStrLn row
              nAll := nAll + 1
              if k == "thm" then
                hThms.putStrLn row
                nThms := nThms + 1
        return (certMods, nThms, nAll)
    totalMods := totalMods + certMods
    totalThms := totalThms + nThms
    totalAll := totalAll + nAll
  hThms.flush
  hAll.flush
  IO.println s!"certs={certCount} cert_modules={totalMods} thms={totalThms} all_decls={totalAll}"
