import Percolator.Core.Audit.Headline
import Percolator.Core.Audit.Never
import Percolator.Core.Audit.NoRug
import Percolator.Core.Audit.Exit
import Percolator.Core.Audit.InitDex
import Percolator.Core.Audit.CreateMarket
import Percolator.Core.Audit.Cranks
import Percolator.Core.Audit.PayIn
import Percolator.Core.Audit.WithdrawCollateral
import Percolator.Core.Audit.PotPayout
import Percolator.Core.Audit.Portfolio
import Percolator.Core.Audit.TradeOp11
import Percolator.Core.Audit.TradeOp23
import Percolator.Core.Audit.Takeover
import Percolator.Core.Audit.ClearPosition
import Percolator.Core.Audit.CloseThin
import Percolator.Core.Audit.Resolve
import Percolator.Core.Audit.OwnerOps
import Percolator.Core.Audit.ExactCounts
import Percolator.Core.Audit.Program

open Lean Meta Elab Command

namespace K0101

structure St where
  dep : NameMap Bool := {}
  done : NameSet := {}
  order : Array Name := #[]
  inds : NameSet := {}

abbrev M := StateRefT St MetaM

def newName (root n : Name) : Name := root ++ n

/-- Is `n` built on `target`? Only constants of `Percolator` can be. -/
partial def depends (target : Name) (n : Name) : M Bool := do
  if n == target then return true
  if let some b := (← get).dep.find? n then return b
  let env ← getEnv
  let some info := env.find? n | return false
  let some idx := env.getModuleIdxFor? n | return false
  unless (env.header.moduleNames[idx.toNat]!).getRoot == `Percolator do return false
  modify fun s => { s with dep := s.dep.insert n false }
  let used := info.type.getUsedConstants ++ match info with
    | .defnInfo d => d.value.getUsedConstants
    | .thmInfo t => t.value.getUsedConstants
    | .opaqueInfo o => o.value.getUsedConstants
    | .inductInfo i => i.ctors.toArray
    | .ctorInfo c => #[c.induct]
    | .recInfo r => r.all.toArray
    | _ => #[]
  let mut found := false
  for u in used do
    if ← depends target u then found := true
  modify fun s => { s with dep := s.dep.insert n found }
  return found

def rewrite (root target : Name) (dep : NameMap Bool) (p : Expr) (e : Expr) : Expr :=
  e.replace fun
    | .const n ls =>
      if n == target then some p
      else if dep.find? n == some true then some (mkApp (.const (newName root n) ls) p) else none
    | .proj t i s =>
      if dep.find? t == some true then
        some (.proj (newName root t) i (rewriteProj root target dep p s)) else none
    | _ => none
where rewriteProj (root target : Name) (dep : NameMap Bool) (p s : Expr) : Expr :=
  s.replace fun
    | .const n ls =>
      if n == target then some p
      else if dep.find? n == some true then some (mkApp (.const (newName root n) ls) p) else none
    | _ => none

/-- Adds `root.n`, which takes the program as its first argument, and before it all that it needs. -/
partial def copy (root target : Name) (ty : Expr) (n : Name) : M Unit := do
  if n == target || (← get).done.contains n then return
  unless ← depends target n do return
  let env ← getEnv
  let some info := env.find? n | return
  match info with
  | .ctorInfo c => copy root target ty c.induct; return
  | .recInfo r => for i in r.all do copy root target ty i
                  return
  | _ => pure ()
  modify fun s => { s with done := s.done.insert n }
  let used := info.type.getUsedConstants ++ match info with
    | .defnInfo d => d.value.getUsedConstants
    | .thmInfo t => t.value.getUsedConstants
    | .opaqueInfo o => o.value.getUsedConstants
    | .inductInfo i => Id.run do
        let mut a := #[]
        for c in i.ctors do
          if let some c := env.find? c then a := a ++ c.type.getUsedConstants
        return a
    | _ => #[]
  for u in used do
    unless u == n do copy root target ty u
  let dep := (← get).dep
  withLocalDeclD `P ty fun p => do
    let re := rewrite root target dep p
    match info with
    | .defnInfo d =>
      addDecl <| .defnDecl { d with
        name := newName root n, type := ← mkForallFVars #[p] (re d.type), value := ← mkLambdaFVars #[p] (re d.value)
        all := [newName root n] }
      setReducibilityStatus (newName root n) (← getReducibilityStatus n)
    | .opaqueInfo o =>
      addDecl <| .defnDecl { name := newName root n, levelParams := o.levelParams
                             type := ← mkForallFVars #[p] (re o.type), value := ← mkLambdaFVars #[p] (re o.value)
                             hints := .opaque, safety := .safe }
    | .thmInfo t =>
      addDecl <| .thmDecl { t with
        name := newName root n, type := ← mkForallFVars #[p] (re t.type), value := ← mkLambdaFVars #[p] (re t.value)
        all := [newName root n] }
    | .inductInfo i =>
      let ctors ← i.ctors.mapM fun c => do
        let some (.ctorInfo ci) := env.find? c | throwError "no constructor {c}"
        return { name := newName root c, type := ← mkForallFVars #[p] (re ci.type) : Constructor }
      addDecl <| .inductDecl i.levelParams (i.numParams + 1)
        [{ name := newName root n, type := ← mkForallFVars #[p] (re i.type), ctors }] false
      mkCasesOn (newName root n)
      modify fun s => { s with inds := s.inds.insert n }
      for f in getStructureFieldsOf env n do copy root target ty f
    | _ => throwError "cannot copy {n}"
  modify fun s => { s with order := s.order.push n }
where getStructureFieldsOf (env : Environment) (n : Name) : Array Name :=
  match getStructureInfo? env n with
  | some i => i.fieldNames.map (n ++ ·)
  | none => #[]

/-- His own rule (`scripts/AxiomAudit.lean`): a `Prop` without parameters on an Audit page is a sentence. -/
def sentences (env : Environment) (under : Name) : Array (Name × Name) := Id.run do
  let mut out := #[]
  for (module, data) in env.header.moduleNames.zip env.header.moduleData do
    unless under.isPrefixOf module do continue
    for n in data.constNames do
      let some info := env.find? n | continue
      let isDef := match info with | .defnInfo _ | .inductInfo _ => true | _ => false
      if isDef && info.type.consumeMData == .sort .zero &&
          !([`AtLeastThisManyAccounts, `ExactlyThisManyAccounts].any (·.isSuffixOf n)) then
        out := out.push (module, n)
  return out

elab "#abstract " target:ident " under " under:ident " as " root:ident : command => liftTermElabM do
  let t ← realizeGlobalConstNoOverload target
  let some ti := (← getEnv).find? t | throwError "no {t}"
  let all := sentences (← getEnv) under.getId
  let act : M Unit := do
    for (_, n) in all do copy root.getId t ti.type n
  let ((), st) ← act.run {}
  let mine := all.filter fun (_, n) => st.dep.find? n == some true
  let free := all.filter fun (_, n) => st.dep.find? n != some true
  logInfo m!"{all.size} sentences, {mine.size} speak of {t}, {free.size} do not: {free.map (·.2)}"
  logInfo m!"{st.order.size} constants copied; inductive ones: {st.inds.toList}"
  let mut bad := #[]
  for (_, n) in mine do
    let lhs := mkApp (.const (newName root.getId n) []) (.const t [])
    unless ← withTransparency .all (isDefEq lhs (.const n [])) do bad := bad.push n
  logInfo m!"{mine.size - bad.size} copies are by definition the sentence itself at {t}; the others: {bad}"
  withLocalDeclD `P ti.type fun p => do
    let parts := mine.toList.map fun (_, n) => mkApp (.const (newName root.getId n) []) p
    let body := parts.foldr (fun a b => mkAnd a b) (.const ``True [])
    addAndCompile <| .defnDecl { name := root.getId ++ `Kept, levelParams := [], type := ← mkForallFVars #[p] (.sort .zero)
                                 value := ← mkLambdaFVars #[p] body, hints := .abbrev, safety := .safe }
  for (m, n) in mine do logInfo m!"{m}: {n}"

end K0101

set_option maxHeartbeats 0 in
#abstract Percolator.Core.program under Percolator.Core.Audit as K0101.P
#check @K0101.P.Kept
#print axioms K0101.P.Kept
