import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Compiler.LowerTrace
import LeanSVM.Compiler.OldRegFacts
import LeanSVM.Compiler.DataLenBoundsCertify
import LeanSVM.Compiler.StackReport
open Lean LeanSVM LeanSVM.Compiler

def otherCmp : CmpOp → CmpOp
  | .eq => .ne | .ne => .eq | .ult => .ule | .ule => .ult | .ugt => .uge | .uge => .ugt
  | .slt => .sle | .sle => .slt | .sgt => .sge | .sge => .sgt

def swap2 (a : Array VReg) : Option (Array VReg) := Id.run do
  for i in [0:a.size] do
    for j in [i+1:a.size] do
      if a[i]! != a[j]! then return some ((a.set! i a[j]!).set! j a[i]!)
  return none

def terms (t : LeanSVM.Compiler.Term) : List (String × LeanSVM.Compiler.Term) :=
  let edge (ta ea : Array VReg) (mk : Array VReg → Array VReg → LeanSVM.Compiler.Term) : List (String × LeanSVM.Compiler.Term) :=
    (match swap2 ta with | some a => [("args-t", mk a ea)] | none => []) ++
    (match swap2 ea with | some a => [("args-e", mk ta a)] | none => [])
  match t with
  | .jmp b a => match swap2 a with | some a => [("args", .jmp b a)] | none => []
  | .br c t ta e ea => [("targets", .br c e ea t ta)] ++ edge ta ea fun x y => .br c t x e y
  | .brCmp o l r t ta e ea => [("cmp", .brCmp (otherCmp o) l r t ta e ea), ("targets", .brCmp o l r e ea t ta)] ++
      edge ta ea fun x y => .brCmp o l r t x e y
  | .brCmpImm o l i t ta e ea => [("cmp", .brCmpImm (otherCmp o) l i t ta e ea), ("imm", .brCmpImm o l (i+1) t ta e ea),
      ("targets", .brCmpImm o l i e ea t ta)] ++ edge ta ea fun x y => .brCmpImm o l i t x e y
  | _ => []

/-- `near` is the register that the last call or load gave. -/
def stmts (near : Option VReg) (s : Stmt) : List (String × Stmt) :=
  let n (r : VReg) (mk : VReg → Stmt) : List (String × Stmt) := match near with
    | some x => if x != r then [("after", mk x)] else []
    | none => []
  match s with
  | .constImm d v => [("const", .constImm d (v + 1))]
  | .binOp o d l r => (if o.isCommutative || l == r then [] else [("order", .binOp o d r l)]) ++ n l (.binOp o d · r) ++ n r (.binOp o d l ·)
  | .binImm o d l i => [("imm", .binImm o d l (i + 1))] ++ n l (.binImm o d · i)
  | .cmp o d l r => [("cmp", .cmp (otherCmp o) d l r)] ++ n l (.cmp o d · r)
  | .load z d b off => [("off", .load z d b (off + 8))]
  | .store z b off v => [("off", .store z b (off + 8) v)] ++ n v (.store z b off ·)
  | .call d f a => (match swap2 a with | some a => [("args", .call d f a)] | none => [])
  | .callTagWord t w f a => [("results", .callTagWord w t f a)] ++ (match swap2 a with | some a => [("args", .callTagWord t w f a)] | none => [])
  | .syscall d f a => (match swap2 a with | some a => [("args", .syscall d f a)] | none => [])
  | _ => []

def gives : Stmt → Option VReg
  | .call (some d) _ _ | .callTagWord _ d _ _ | .load _ d _ _ => some d
  | _ => none

def changed (p : Program) : Array (String × Program) := Id.run do
  let mut out := #[]
  for fi in [0:p.helpers.size + 1] do
    let f := if fi == 0 then p.entry else p.helpers[fi - 1]!
    let put (b : Nat) (bl : Block) : Program :=
      let f := { f with blocks := f.blocks.set! b bl }
      if fi == 0 then { p with entry := f } else { p with helpers := p.helpers.set! (fi - 1) f }
    for b in [0:f.blocks.size] do
      let bl := f.blocks[b]!
      for (w, t) in terms bl.term do out := out.push (s!"{f.name} b{b} end {w}: {reprStr bl.term}", put b { bl with term := t })
      let mut near := none
      for i in [0:bl.stmts.size] do
        let s := bl.stmts[i]!
        for (w, s') in stmts near s do
          out := out.push (s!"{f.name} b{b} s{i} {w}: {reprStr s} => {reprStr s'}", put b { bl with stmts := bl.stmts.set! i s' })
        if (gives s).isSome then near := gives s
  return out

@[noinline] def timed {α : Type} (what : String) (size : α → Nat) (f : Unit → α) : IO α := do
  let t ← IO.monoMsNow
  let a := f ()
  let n := size a
  if n == 987654321 then IO.println "large"
  IO.println s!"STAGE {what} {(← IO.monoMsNow) - t} ms ({n})"
  (← IO.getStdout).flush
  return a

def main (args : List String) : IO UInt32 := do
  let mode :: modS :: declS :: rest := args | return 2
  initSearchPath (← findSysroot)
  searchPathRef.modify ((".lake/build/lib/lean" : System.FilePath) :: ·)
  let env ← importModules #[{ module := modS.toName }] {}
  let size {α : Type} (e : Except String α) : Nat := match e with | .ok _ => 1 | .error _ => 0
  if mode == "stages" then
    let .ok p ← timed "lower" size fun _ => lowerEntrypoint env declS.toName | return 1
    discard <| timed "gate" (fun o => if o.isSome then 1 else 0) fun _ => compileGate true p
    let .ok r ← timed "optimize, allocate, emit" size fun _ => certifyLoweredProgram declS.toName p | return 1
    discard <| timed "register facts" List.length fun _ => LowerRegFacts.computeRegFacts p
    discard <| timed "narrow facts" List.length fun _ => LowerNarrowMask.computeNarrowFacts p
    discard <| timed "lowering check" size fun _ => LowerTrace.emit env declS.toName p
    discard <| timed "read-bounds line" String.length fun _ => DataLenBounds.readBoundsStatus r.optProg
    discard <| timed "check-spill" (fun o => if o.isSome then 1 else 0) fun _ => StackReport.refusal r
    return 0
  let res ← match compileEntrypointCertifiedStrict env declS.toName with
    | .ok r => pure r
    | .error e => IO.println s!"{declS}: refused: {e}"; return 1
  let p := res.rawProg
  if mode == "facts" then
    let t0 ← IO.monoMsNow
    let old := (OldRegFacts.computeRegFacts p)
    let n := old.length
    let t1 ← IO.monoMsNow
    let new := (LowerRegFacts.computeRegFacts p)
    let m := new.length
    let t2 ← IO.monoMsNow
    let eq := reprStr old == (reprStr new)
    let total := new.foldl (fun n e => n + e.2.length) 0
    IO.println s!"FACTS {declS} entries {n}/{m} facts {total} equal {eq} old {t1 - t0} ms new {t2 - t1} ms"
    return if eq then 0 else 1
  let every := (rest.head?.bind (·.toNat?)).getD 1
  let all := changed p
  let mut kept := 0
  let mut tried := 0
  for (what, q) in all, i in [0:all.size] do
    if i % every != 0 then continue
    tried := tried + 1
    if let .ok _ := LowerTrace.emit env declS.toName q then
      kept := kept + 1
      IO.println s!"KEPT {declS} {what.replace "\n" " "}"
  let same := match LowerTrace.emit env declS.toName p with | .ok _ => true | .error _ => false
  IO.println s!"MUTANTS {declS} tried {tried} accepted {kept} unchanged accepted {same}"
  return 0
