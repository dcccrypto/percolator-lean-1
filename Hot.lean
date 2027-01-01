import Lean
/-! `#hot n ms`: kernel time of each theorem and definition of module `n`; those above `ms` are taken apart, and the
steps of the proof that take the time are printed. -/
open Lean Meta Elab Command
namespace Hot

def timed (e : Expr) : MetaM Nat := do
  let e ← instantiateMVars e
  let env ← getEnv
  let lctx ← getLCtx
  let t0 ← IO.monoMsNow
  match Kernel.check env lctx e with
  | .ok _ => pure ()
  | .error _ => IO.println "   (kernel refuses this piece alone)"
  return (← IO.monoMsNow) - t0

def short (e : Expr) : MetaM String := do
  let f ← withOptions (fun o => pp.maxSteps.set (pp.deepTerms.set (pp.proofs.set o false) false) 300) (ppExpr e)
  return (f.pretty 400).take 420 |>.toString

partial def hot (limit : Nat) (path : String) (e : Expr) : MetaM Unit := do
  match e with
  | .mdata _ b => hot limit path b
  | .lam n t b i => withLocalDecl n i t fun x => hot limit path (b.instantiate1 x)
  | .letE n t v b _ => do
    piece n v
    withLetDecl n t v fun x => hot limit path (b.instantiate1 x)
  | .app (.lam n t b i) v => do
    piece n v
    withLocalDecl n i t fun x => hot limit path (b.instantiate1 x)
  | _ =>
    let f := e.getAppFn
    let args := e.getAppArgs
    if f.isLambda then return ← hot limit path (.app (.app f args[0]!) args[1]!)
    if f.isConstOf ``letFun && args.size == 4 then
      if let .lam n t b i := args[3]! then
        piece n args[2]!
        return ← withLocalDecl n i t fun x => hot limit path (b.instantiate1 x)
    let whole ← timed e
    if whole < limit then return
    let mut parts := 0
    for a in args do
      if a.isFVar || a.isConst || a.isLit then continue
      let t ← timed a
      parts := parts + t
      if t ≥ limit then
        if ← (isProof a <|> pure false) then hot limit s!"{path}/{f.constName?.getD `_}" a
        else IO.println s!"   {t} ms term at {path}: {← short a}"
    if whole > parts + limit then
      IO.println s!"   {whole - min parts whole} ms ITSELF of {whole} at {path}: {f.constName?.getD `_} : {← (do short (← inferType e)) <|> pure "?"}"
where
  piece (n : Name) (v : Expr) : MetaM Unit := do
    let t ← timed v
    if t ≥ limit then
      IO.println s!"   {t} ms have {n} at {path}"
      hot limit s!"{path}/{n}" v

elab "#hot " m:ident ms:num : command => liftTermElabM do
  let env ← getEnv
  let some idx := env.getModuleIdx? m.getId | throwError "no module"
  let mut total := 0
  for c in env.header.moduleData[idx.toNat]!.constNames do
    let some info := env.find? c | continue
    let some v := info.value? (allowOpaque := true) | continue
    let t ← timed v
    total := total + t
    if t ≥ ms.getNat then
      IO.println s!"{t} ms {c}"
      hot ms.getNat "" v
  IO.println s!"TOTAL {total} ms {m.getId}"
end Hot
