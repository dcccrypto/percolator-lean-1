import LeanSVM.Runtime
import LeanSVM.Compiler.CertifyDriver
/-! lane MODULE NAMES CASES OUTDIR: compile every program with and without the checks, and run its source on the cases. -/
open Lean LeanSVM LeanSVM.Compiler

def unhex (s : String) : ByteArray :=
  let v (c : Char) : UInt8 := if c ≥ 'a' then (c.toNat - 87).toUInt8 else (c.toNat - 48).toUInt8
  let rec go : List Char → ByteArray → ByteArray
    | a :: b :: r, o => go r (o.push (v a * 16 + v b))
    | _, o => o
  go s.toList ByteArray.empty
def hex (b : List UInt8) : String :=
  let d (n : UInt8) : Char := if n < 10 then Char.ofNat (48 + n.toNat) else Char.ofNat (87 + n.toNat)
  if b.isEmpty then "-" else String.ofList (b.flatMap fun x => [d (x / 16), d (x % 16)])
def le64 (v : UInt64) : List UInt8 := (List.range 8).map fun i => (v >>> (8 * i).toUInt64).toUInt8
def fill (v : UInt8) (n : Nat) : List UInt8 := List.replicate n v

/-- The input as the runtime writes it: two writable accounts with 256 bytes each. -/
def input (prog : UInt8) (a b : ByteArray) : ByteArray :=
  let acc (k : UInt8) (d : ByteArray) : List UInt8 :=
    [255, 0, 1, 0, 0, 0, 0, 0] ++ fill k 32 ++ fill prog 32 ++ le64 10000000000 ++ le64 d.size.toUInt64 ++ d.toList ++
      fill 0 10240 ++ le64 0xFFFFFFFFFFFFFFFF
  ⟨(le64 2 ++ acc 1 a ++ acc 2 b ++ le64 0 ++ fill prog 32).toArray⟩

def parse (s : String) : Name := s.splitOn "." |>.foldl .str .anonymous

unsafe def run (env : Environment) (modN : Name) (out : System.FilePath) (cases : List (ByteArray × ByteArray)) (line : String) : IO Unit := do
  let p := line.splitOn " " |>.headD ""
  let n := .str modN p
  let t0 ← IO.monoMsNow
  let save (tag : String) (r : Except String ByteArray) : IO Unit := do
    match r with
    | .ok b => IO.FS.writeBinFile (out / s!"{p}.{tag}.so") b; IO.println s!"C {p} {tag} ok"
    | .error e => IO.println s!"C {p} {tag} no {((e.replace "\n" " ").take 260).toString}"
  save "plain" ((compileEntrypoint env n).map (·.elfBytes))
  let t1 ← IO.monoMsNow
  save "cert" ((compileEntrypointCertifiedStrict env n).map (·.elfBytes))
  let t2 ← IO.monoMsNow
  match env.evalConst (Ptr → SolanaM Unit) {} n with
  | .error e => IO.println s!"C {p} eval no {e}"
  | .ok f =>
    let mut i := 0
    for (a, b) in cases do
      let bytes := input 9 a b
      let mem : UInt64 → UInt8 := fun x => if x ≥ ACC_MEM_LO && (x - ACC_MEM_LO).toNat < bytes.size then bytes.get! (x - ACC_MEM_LO).toNat else 0
      let s : SvmState := { mem, stackSp := 0x20003FFF8, callerProgramId := fill 9 32, slot := 7, epoch := 3, leaderScheduleEpoch := 4, unixTimestamp := 1000, epochStartTimestamp := 900 }
      let d1 := (ACC_MEM_LO + 96).toNat
      let d2 := d1 + 256 + 10240 + 8 + 88
      match f ACC_MEM_LO s with
      | .ok () t =>
        let rd (at' : Nat) := (List.range 256).map fun k => t.mem (at' + k).toUInt64
        IO.println s!"R {p} {i} ok {hex (rd d1)} {hex (rd d2)} {hex t.returnData} {",".intercalate (t.logs.map (·.replace " " "/"))}"
      | .err c _ => IO.println s!"R {p} {i} err {c}"
      i := i + 1
  let t3 ← IO.monoMsNow
  IO.println s!"T {p} {t1 - t0} {t2 - t1} {t3 - t2}"
  (← IO.getStdout).flush

unsafe def main (args : List String) : IO UInt32 := do
  let [m, names, cases, out] := args | return 2
  initSearchPath (← findSysroot)
  searchPathRef.modify ((".lake" : System.FilePath) / "build" / "lib" / "lean" :: ·)
  let env ← importModules #[{ module := parse m }] {}
  let cs := (← IO.FS.lines cases).toList.map fun l => match l.splitOn " " with | [a, b] => (unhex a, unhex b) | _ => default
  for l in (← IO.FS.lines names).toList do
    if l != "" then run env (parse m) out cs l
  return 0
