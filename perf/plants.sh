#!/usr/bin/env bash
# Plant false proofs and sorry proofs in each kind of packed module (side, apart, late)
# and confirm that `lean-svm certify --kernel-proof` refuses every one while accepting the clean control.
set -euo pipefail

MOD=Examples.Counter
DECL=Examples.Counter.entrypoint
OUT="$PWD/../out"
mkdir -p "$OUT"

python3 -I - <<'PY'
p = 'LeanSVM/Compiler/CertKernel.lean'
s = open(p).read()

old_sig = """def renderKernelModules (env : Environment) (modName targetMod : String) (entry : Name)
    (res : CertifiedCompileResult) (so : ByteArray) (jobs : Nat) :"""
new_sig = """def renderKernelModules (env : Environment) (modName targetMod : String) (entry : Name)
    (res : CertifiedCompileResult) (so : ByteArray) (jobs : Nat) (plant : String := "") :"""
assert s.count(old_sig) == 1, "old_sig not found uniquely"
s = s.replace(old_sig, new_sig, 1)

old_call = "  let mods ← match renderKernelModules env modName targetMod entry res so jobs with"
new_call = """  let plant := (← IO.getEnv "LSVM_PLANT").getD ""
  let mods ← match renderKernelModules env modName targetMod entry res so jobs plant with"""
assert s.count(old_call) == 1, "old_call not found uniquely"
s = s.replace(old_call, new_call, 1)

anchor = '  let footer := s!"end {modName}\\n"'
plant_code = """  let parts : CertDump.CertParts := match plant with
    | "side0_bad" =>
      { parts with side := (match parts.side with
          | h :: t => (h ++ "\\ntheorem plant_side0_bad : _root_.False := _root_.True.intro\\n") :: t
          | [] => []) }
    | "side1_bad" =>
      { parts with side := (match parts.side with
          | h :: h2 :: t => h :: (h2 ++ "\\ntheorem plant_side1_bad : _root_.False := _root_.True.intro\\n") :: t
          | xs => xs) }
    | "apart_bad" =>
      { parts with apart := (match parts.apart with
          | (n, txt) :: t => (n, txt ++ "\\ntheorem plant_apart_bad : _root_.False := _root_.True.intro\\n") :: t
          | [] => []) }
    | "late_bad" =>
      { parts with late := (match parts.late with
          | (n, nd, txt) :: t => (n, nd, txt ++ "\\ntheorem plant_late_bad : _root_.False := _root_.True.intro\\n") :: t
          | [] => []) }
    | "side0_sorry" =>
      { parts with side := (match parts.side with
          | h :: t => (h.replace "by decide +kernel" "by sorry") :: t
          | [] => []) }
    | "side1_sorry" =>
      { parts with side := (match parts.side with
          | h :: h2 :: t => h :: (h2.replace "by kernel_rfl" "by sorry") :: t
          | xs => xs) }
    | "apart_sorry" =>
      { parts with apart := (match parts.apart with
          | (n, txt) :: t => (n, txt.replace "by decide +kernel" "by sorry") :: t
          | [] => []) }
    | "late_sorry" =>
      { parts with late := List.map (fun (n, nd, txt) =>
          if n == "supplied" then (n, nd, txt.replace "by decide +kernel" "by sorry") else (n, nd, txt)) parts.late }
    | _ => parts
""" + anchor
assert s.count(anchor) == 1, "anchor not found uniquely"
s = s.replace(anchor, plant_code, 1)
open(p, 'w').write(s)
PY

lake build LeanSVM.Compiler.CertKernel
lake build lean-svm "$MOD" > /dev/null
bin=.lake/build/bin/lean-svm

echo "=== control: LSVM_PLANT=none ==="
LSVM_PLANT=none lake env "$bin" certify "$MOD" "$DECL" --kernel-proof > "$OUT/plant-none.log" 2>&1
grep -q "kernel-proof PASS:" "$OUT/plant-none.log" || { cat "$OUT/plant-none.log"; exit 1; }
cert=$(sed -n 's/^certificate : //p' "$OUT/plant-none.log")
cdir=$(dirname "$cert")
echo "control PASS: $(basename "$cert"), modules=$(ls "$cdir"/*.lean | wc -l)"
ls "$cdir"/*_side0.lean "$cdir"/*_side1.lean "$cdir"/*_late0.lean > /dev/null
if ls "$cdir"/*_apart_*.lean >/dev/null 2>&1; then
  echo "FAIL: apart modules should have been packed into side"
  exit 1
fi
echo "confirmed packed split layout: side0, side1, late0 present; 0 apart files"

# Smoke-test dump_stmts.lean on the control certificate right away.
python3 -I - "$cdir" "$OUT/smoke.args" <<'PY'
import os, re, sys
rp, out = sys.argv[1], sys.argv[2]
oleans = sorted(f[:-6] for f in os.listdir(rp) if f.endswith('.olean'))
finals = [m for m in oleans if re.fullmatch(r'LsvmKernelCert_[0-9a-f]+', m)]
assert len(finals) == 1, (rp, finals)
open(out, 'w').write(f"{os.path.abspath(rp)}\t{finals[0]}\tExamples.Counter.entrypoint\tcontrol\t{','.join(oleans)}\n")
PY
IFS=$'\t' read -r s_dir s_mod s_entry s_sha s_oleans < "$OUT/smoke.args"
lake env lean --run ../ci/perf/dump_stmts.lean "$s_dir" "$s_mod" "$s_entry" "$s_sha" "$s_oleans" "$OUT/smoke" | tee "$OUT/smoke.summary"
test -s "$OUT/smoke.thms"
rm -f "$OUT/smoke.thms" "$OUT/smoke.all" "$OUT/smoke.args"

check_refused() {
  local kind=$1 want=$2 log="$OUT/plant-$1.log"
  if LSVM_PLANT="$kind" lake env "$bin" certify "$MOD" "$DECL" --kernel-proof > "$log" 2>&1; then
    echo "FAIL: plant $kind was ACCEPTED"
    cat "$log"
    exit 1
  fi
  if ! grep -qE "$want" "$log"; then
    echo "FAIL: plant $kind failed for unexpected reason (wanted /$want/)"
    tail -30 "$log"
    exit 1
  fi
  echo "plant $kind refused ($want): OK"
}

check_refused side0_bad "type mismatch|Type mismatch|plant_side0_bad"
check_refused side1_bad "type mismatch|Type mismatch|plant_side1_bad"
check_refused apart_bad "type mismatch|Type mismatch|plant_apart_bad"
check_refused late_bad  "type mismatch|Type mismatch|plant_late_bad"
check_refused side0_sorry "unexpected axioms.*sorryAx"
check_refused side1_sorry "unexpected axioms.*sorryAx"
check_refused apart_sorry "unexpected axioms.*sorryAx"
check_refused late_sorry  "unexpected axioms.*sorryAx"
echo "ALL 8 PLANTS REFUSED + CONTROL PASSED"
