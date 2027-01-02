# `read-back` with TAMPER=k changes the compiled loop before (MODE=fresh) or after (MODE=stale) the text is made from it
p='LeanSVM/Compiler/CertKernel.lean'; s=open(p).read()
a='/-- The lowered program and the read-back of its functions. -/'; assert s.count(a)==1
s=s.replace(a,'''partial def tamperCode (k : Nat) (d : MonoDecl) : MonoCode → MonoCode
  | .letBind v (.atom (.lit (.uint64 1))) b => .letBind v (.atom (.lit (.uint64 (if k == 1 then 2 else 1)))) (tamperCode k d b)
  | .letBind v (.app f xs) b =>
    let at' := d.params.length - 3
    let xs := if k == 2 && f == d.name then xs.zipIdx.map (fun (x, i) => if i == at' then .var (d.params[at']!) else x)
      else if k == 3 && !(toString f).startsWith "UInt64" && f != d.name then
        xs.zipIdx.map (fun (x, i) => if i == 1 then .var (d.params[at']!) else x)
      else xs
    .letBind v (.app f xs) (tamperCode k d b)
  | .letBind v r b => .letBind v r (tamperCode k d b)
  | .jp j ps jb b => .jp j ps (tamperCode k d jb) (tamperCode k d b)
  | .cases s alts dflt => .cases s (alts.map fun (t, ps, b) => (t, ps, tamperCode k d b)) (dflt.map (tamperCode k d))
  | c => c

def tamper (k : Nat) (m : MonoProgram) : MonoProgram :=
  { m with decls := m.decls.map fun d =>
      if (toString d.name).startsWith "LeanSVM.Verify.StepLoop.steps._at_" then { d with body := tamperCode k d d.body } else d }

'''+a)
a='  match readBackParts env entry with\n  | .error e =>'; assert s.count(a)==1
s=s.replace(a,'''  let k := ((← IO.getEnv "TAMPER").bind (·.toNat?)).getD 0
  let stale := (← IO.getEnv "MODE") == some "stale"
  let parts : Except String (MonoProgram × List MeaningGen.FunctionText × String) := do
    let (m, _) ← LowerExtract.extractForLower env entry
    let (fs, rest) ← MeaningGen.renderEach (if stale then m else tamper k m) (toString entry) (meaningSig env)
    return (tamper k m, fs, rest)
  if k != 0 then
    if let .ok (m, _) := LowerExtract.extractForLower env entry then
      if reprStr m.decls == reprStr (tamper k m).decls then throw (IO.userError "NOT TAMPERED")
  match parts with
  | .error e =>''')
open(p,'w').write(s)
