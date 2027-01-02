open Lean.Compiler.LCNF.ToExpr (ToExprM abstractM mkLambdaM) in
mutual
partial def taggedFun (decl : FunDecl .pure) : ToExprM Expr :=
  ToExpr.withParams decl.params do mkLambdaM decl.params (← tagged decl.value)

partial def tagged (code : Code .pure) : ToExprM Expr := do
  match code with
  | .let decl k =>
    let type ← abstractM decl.type
    let value ← abstractM decl.value.toExpr
    let body ← ToExpr.withFVar decl.fvarId (tagged k)
    return .letE decl.binderName type value body true
  | .fun decl k _ | .jp decl k =>
    let type ← abstractM decl.type
    let value ← taggedFun decl
    let body ← ToExpr.withFVar decl.fvarId (tagged k)
    return .letE decl.binderName type value body true
  | .return fvarId => abstractM (.fvar fvarId)
  | .jmp fvarId args => return mkAppN (← abstractM (.fvar fvarId)) (← args.mapM fun a => abstractM a.toExpr)
  | .unreach type => return mkApp (mkConst `PassLog.unreach) (← abstractM type)
  | .cases c =>
    let alts ← c.alts.mapM fun
      | .alt ctorName params k _ => do
        let body ← ToExpr.withParams params do mkLambdaM params (← tagged k)
        return mkApp2 (mkConst `PassLog.alt) (mkConst ctorName) body
      | .default k => return mkApp (mkConst `PassLog.default) (← tagged k)
    return mkAppN (mkConst `PassLog.cases)
      (#[mkConst c.typeName, ← abstractM c.resultType, ← abstractM (.fvar c.discr)] ++ alts)
end

def expandTagged (typed : Bool) (decls : Array (CodeDecl .pure)) (body : LetValue .pure) : Expr :=
  let xs := decls.map (mkFVar ·.fvarId)
  let wrap (t v : Expr) := if typed then mkApp2 (mkConst `PassLog.typed) t v else v
  let values := decls.map fun
    | .let decl => wrap decl.type decl.value.toExpr
    | .fun decl | .jp decl => wrap decl.type (ToExpr.run' (taggedFun decl) #[])
  let rec go (i : Nat) (subst : Array Expr) : Expr :=
    if h : i < values.size then
      go (i+1) (subst.push ((values[i].abstractRange i xs).instantiateRev subst))
    else
      (body.toExpr.abstract xs).instantiateRev subst
    termination_by values.size - i
  go 0 #[]

def keys2 (params : Array (Param .pure)) (decls : Array (CodeDecl .pure)) (declName : Name)
    (us : List Level) (argMask : Array (Option (Arg .pure))) : CompilerM (Expr × Expr) := do
  let argMask := argMask.popWhile Option.isNone
  let args := argMask.map fun
    | none => .type (.const `PassLog.unused [])
    | some arg => arg
  let mk (typed : Bool) : CompilerM Expr := do
    let body := expandTagged typed decls (.const declName us args)
    let key := ToExpr.run do
      ToExpr.withParams params do
        ToExpr.mkLambdaM params (← ToExpr.abstractM body)
    let pre e := do
      if e.isHeadBetaTarget then return .visit e.headBeta else return .continue
    let key ← Meta.MetaM.run' <| Meta.transform (usedLetOnly := true) key pre
    return (normLevelParams key).1
  return (← mk false, ← mk true)

def mix64 (a b : UInt64) : UInt64 :=
  let c1 : UInt64 := 0x9e3779b97f4a7c15
  let c2 : UInt64 := 0xff51afd7ed558ccd
  let s : UInt64 := b + c1 + (UInt64.shiftLeft a 6) + (UInt64.shiftRight a 2)
  let x : UInt64 := UInt64.xor a s * c2
  UInt64.xor x (UInt64.shiftRight x 32)

partial def hash64 (e : Expr) : StateM (Std.HashMap Expr UInt64) UInt64 := do
  if let some h := (← get)[e]? then return h
  let mix := mix64
  let h ← match e with
    | .app f a => return mix (mix 3 (← hash64 f)) (← hash64 a)
    | .lam _ t b _ => return mix (mix 5 (← hash64 t)) (← hash64 b)
    | .forallE _ t b _ => return mix (mix 7 (← hash64 t)) (← hash64 b)
    | .letE _ t v b _ => return mix (mix (mix 11 (← hash64 t)) (← hash64 v)) (← hash64 b)
    | .proj n i s => return mix (mix (mix 13 n.hash) i.toUInt64) (← hash64 s)
    | .mdata _ b => return mix 17 (← hash64 b)
    | .bvar i => pure (mix 19 i.toUInt64)
    | .const n us => pure (mix (mix 23 n.hash) (hash us))
    | .lit (.natVal n) => pure (mix (mix 29 (hash n)) (hash (toString n)))
    | .lit (.strVal s) => pure (mix 31 (hash s))
    | .sort u => pure (mix 37 (hash u))
    | e => pure (mix 41 e.hash)
  modify (·.insert e h)
  return h

def hasCases (e : Expr) : Bool :=
  (e.find? fun | .const `cases _ => true | _ => false).isSome


def report (kind : String) (fn copy : Name) (k0 k1 k2 : Expr) (mask : Array (Option (Arg .pure))) : SpecializeM Unit := do
  let some dir ← IO.getEnv "PASSLOG_DIR" | return
  let env ← getEnv
  let (h0, s) := (hash64 k0).run {}
  let (h1, s) := (hash64 k1).run s
  let (h2, _) := (hash64 k2).run s
  let home := match env.getModuleIdxFor? copy with
    | some i => toString env.header.moduleNames[i.toNat]!
    | none => "self"
  let caller := (← read).declName
  let m := String.join (mask.toList.map fun a => if a.isSome then "1" else "0")
  let line := "\t".intercalate [kind, toString env.mainModule, toString caller, toString fn, toString copy,
    home, toString h0, toString h1, toString h2, toString (hasCases k0), m]
  let f := s!"{dir}/{env.mainModule}.tsv"
  IO.FS.withFile f .append fun h => h.putStr (line ++ "\n")
  if let some want ← IO.getEnv "PASSLOG_KEYS" then
    if (want.splitOn ",").any fun w => w == "all" || w == toString copy then
      IO.FS.withFile s!"{dir}/{env.mainModule}.keys" .append fun h =>
        h.putStr s!"=== {kind} {copy} in {caller}\nK0 {k0}\nK1 {k1}\nK2 {k2}\n"
