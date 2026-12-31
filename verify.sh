#!/usr/bin/env bash
# The whole of his gate on the change, the old certify log of Core beside the new one, and a planted fault.
set -uo pipefail
W=$GITHUB_WORKSPACE; O=$W/out; mkdir -p $O
cd $W/src
note() { echo "$*" | tee -a $O/summary.txt; }
cmd=$(awk "/<<'EOF'\$/{f=1;next} /^EOF\$/{f=0} f" scripts/build-and-test.sh | grep -E "build/percolator\.so")
lake build lean-svm:lean-svm Percolator.Core.Program 2>&1 | tail -3
d=$PWD/.lake/packages/lean-svm/.lake/build
core() { mkdir -p build; LEAN_PATH="$d/lib/lean:.lake/build/lib/lean" "$d/bin/lean-svm" $cmd < /dev/null > $O/$1 2>&1; note "$1 exit $?"; sha256sum build/percolator.so | tee -a $O/summary.txt; stat -c '%s bytes' build/percolator.so | tee -a $O/summary.txt; }
core certify-core-old.log
python3 -B $W/kit/change.py .
lake build Percolator.Core.Program 2>&1 | tail -2
core certify-core-new.log
python3 -I - <<'PY'
import json, hashlib, re
b = open("build/percolator.so", "rb").read()
s = open("programs.json").read()
old = next(p for p in json.loads(s) if p["file"] == "percolator.so")
s = s.replace(old["sha256"], hashlib.sha256(b).hexdigest()).replace('"size": %d,' % old["size"], '"size": %d,' % len(b), 1)
open("programs.json", "w").write(s)
PY
git diff | tee $O/change.diff
rm -rf build
./scripts/build-and-test.sh > $O/build-and-test.log 2>&1; note "build-and-test.sh exit $?"
grep -E '^test result|^ERROR|^=== ' $O/build-and-test.log | tee -a $O/summary.txt
(cd build && sha256sum *.so) | tee $O/so-new.sha256
lake build --wfail Percolator > $O/proofs.log 2>&1; note "lake build --wfail Percolator exit $?"
grep -m10 -A6 '^error' $O/proofs.log
lake env lean -DwarningAsError=true scripts/AxiomAudit.lean > $O/axioms.log 2>&1; note "AxiomAudit exit $?"
for s in check_orphans check_lines check_docs ops_table; do python3 -B scripts/$s.py > $O/$s.log 2>&1; note "$s.py exit $?"; done
python3 -B scripts/check_certified_artifacts.py --check-build-dir build > $O/artifacts.log 2>&1; note "check_certified_artifacts exit $?"
git status --short | tee -a $O/summary.txt
python3 -B $W/kit/change.py . plant
lake build Percolator.Core.Proofs.PriceSide Percolator.Core.Proofs.PriceMove > $O/plant.log 2>&1; note "planted swapped arms: proofs exit $? (must not be 0)"
grep -m3 '^error' $O/plant.log | tee -a $O/summary.txt
cat $O/summary.txt
