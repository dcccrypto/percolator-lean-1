# Replay timing on the built main, two versions of the script, then with one probe declaration. Run inside svm/.
T="LeanSVM.Svm.CheckerDeclTest LeanSVM.Svm.CheckerTest LeanSVM.Verify.DslCheckedResultTest"
git checkout -q -f --detach 92f60822 && git clean -fdq
lake build > $OUT/r2m.log 2>&1; echo "lake build=$? $(tail -1 $OUT/r2m.log)"
for v in old new; do
  s=$(date +%s); bash "$R/289-$v/check-kernel.sh" $T > $OUT/r2-289-$v.log 2>&1; rc=$?
  echo "CLEAN $v exit=$rc seconds=$(( $(date +%s) - s ))"; grep -E "PASSED|other proofs|error|rror" $OUT/r2-289-$v.log | head -6
done
printf '\nopen Lean in\nrun_cmd Elab.Command.liftCoreM <| withOptions (fun o => debug.skipKernelTC.set o true) <|\n  addDecl (.thmDecl { name := `LeanSVM.plantedProbe, levelParams := [], type := mkConst ``True, value := mkConst ``False })\n' >> LeanSVM/Sha256.lean
printf '\ntheorem LeanSVM.plantedProbe : True := True.intro\n' >> LeanSVM/Keccak256.lean
python3 - <<'PY'
p = 'LeanSVM/Sha256.lean'
s = open(p).read()
s = s.replace('\nnamespace LeanSVM.Sha256', '\nimport Lean.Elab.Command\n\nnamespace LeanSVM.Sha256', 1) if '\nimport ' not in s else 'import Lean.Elab.Command\n' + s
open(p, 'w').write(s)
PY
lake build LeanSVM.Sha256 LeanSVM.Keccak256 > $OUT/r2-289-plant.log 2>&1; echo "plant build=$?"; grep -E "^error" -A4 $OUT/r2-289-plant.log | head
python3 -B scripts/verify_gate.py LeanSVM/Svm/Checker.lean LeanSVM/Svm/CheckerDeclTest.lean LeanSVM/Svm/CheckerTest.lean LeanSVM/Verify/DslCheckedResultTest.lean > $OUT/r2-289-gate.log 2>&1; echo "PLANTED verify_gate=$?"
lake env leanchecker --fresh LeanSVM.Sha256 > $OUT/r2-289-ctl.log 2>&1; echo "CONTROL one module exit=$?"; grep -iE "error|plantedProbe|mismatch" $OUT/r2-289-ctl.log | head -3
for v in old new; do
  bash "$R/289-$v/check-kernel.sh" $T > $OUT/r2-289-p-$v.log 2>&1; rc=$?
  echo "PLANTED $v exit=$rc"; grep -E "PASSED|rejects|plantedProbe|other proofs|rror" $OUT/r2-289-p-$v.log | head -6
done
git checkout -q LeanSVM/Sha256.lean LeanSVM/Keccak256.lean
lake build LeanSVM.Sha256 LeanSVM.Keccak256 > $OUT/r2-289-undo.log 2>&1; echo "undo=$?"
git status --short | head
