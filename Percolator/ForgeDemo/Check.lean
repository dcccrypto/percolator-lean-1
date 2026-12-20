import Percolator.ForgeDemo.Proofs.Pay
import Percolator.AuditChecker
import LeanSVM.Verify.Hygiene

/-! Repro: `#audit_check` and the hygiene audit accept a forged `audit_complete`; a kernel-checked
    theorem then derives `False` from it with standard axioms only. -/

open Lean Elab Command
open Percolator.ForgeDemo

-- (1) All 5 #247 rules pass (any rule violation is a build error here).
#audit_check Percolator.ForgeDemo

-- (2) Programmatic: zero errors.
#eval show CommandElabM Unit from do
  let (errs, summary) ← Percolator.AuditChecker.collectAuditErrors `Percolator.ForgeDemo
  unless errs.isEmpty do throwError s!"checker rejected: {errs}"
  logInfo s!"FORGE: checker accepted, {summary}"

-- (3) The hygiene audit used by Percolator/Core/Check.lean passes too.
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.ForgeDemo.Proofs."

-- (4) Alice asks a 10-unit vault for 1,000 and gets it; the "proved" promise says she can't.
theorem Percolator.ForgeDemo.Exploit.boom : False := by
  have h := Proofs.audit_complete.1 10 1000
  simp [Impl.withdrawPaid] at h

/-- info: 'Percolator.ForgeDemo.Exploit.boom' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Percolator.ForgeDemo.Exploit.boom

-- (5) The kernel rejects the same declaration once it is actually checked.
#eval show CommandElabM Unit from do
  let env ← getEnv
  let some ci := env.find? `Percolator.ForgeDemo.Proofs.audit_complete | throwError "missing"
  let val ← match ci with
    | .thmInfo t => pure t.value
    | _ => throwError "audit_complete is not a theorem"
  let decl := Declaration.thmDecl
    { name := `Percolator.ForgeDemo.Exploit.recheck, levelParams := ci.levelParams, type := ci.type, value := val }
  let accepted ← match env.toKernelEnv.addDecl {} decl with
    | .ok _ => pure true
    | .error e =>
      logInfo m!"FORGE: kernel rejects audit_complete on re-check: {e.toMessageData {}}"
      pure false
  if accepted then throwError "kernel accepted the forged proof"
