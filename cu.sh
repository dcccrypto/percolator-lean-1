#!/usr/bin/env bash
# Every transaction of the stories, with its CU and the instructions executed. Run in the job's workspace.
set -euo pipefail
W=$GITHUB_WORKSPACE; S=$W/src; O=$W/out; mkdir -p $O/cu/pcs
cd $S
command -v /usr/bin/time >/dev/null || sudo apt-get install -y time
# the patched runner is compiled first: it needs no program, and a fault in the patch shows in minutes
cargo fetch --manifest-path svm-runner/Cargo.toml
cp -r ~/.cargo/registry/src/*/litesvm-0.18.5 $W/litesvm
chmod -R u+w $W/litesvm
python3 -B $W/kit/instrument.py $W/litesvm
sed -i 's|^litesvm = "0.18.5"$|litesvm = { version = "0.18.5", features = ["register-tracing"] }|' svm-runner/Cargo.toml
grep -q 'features = \["register-tracing"\]' svm-runner/Cargo.toml
printf '\n[patch.crates-io]\nlitesvm = { path = "../../litesvm" }\n' >> svm-runner/Cargo.toml
cargo test --manifest-path svm-runner/Cargo.toml --release --no-run 2>&1 | tail -15
# the same compile as build-and-test.sh, for Core
cmd=$(awk "/<<'EOF'\$/{f=1;next} /^EOF\$/{f=0} f" scripts/build-and-test.sh | grep -E "build/percolator\.so")
lake build lean-svm:lean-svm 2>&1 | tail -3
d=$PWD/.lake/packages/lean-svm/.lake/build
run() { # variant name
  local v=$1 out=$O/$1
  mkdir -p $out/pcs build
  cp $W/old/*.so build/
  { lake build Percolator.Core.Program && LEAN_PATH="$d/lib/lean:.lake/build/lib/lean" "$d/bin/lean-svm" $cmd < /dev/null; } > $out/certify.log 2>&1
  echo "$v certify exit $?" | tee -a $O/summary.txt
  tail -5 $out/certify.log
  grep -q "exit 0" <(grep "^$v certify" $O/summary.txt) || return 0
  cp build/percolator.so $out/ && (cd build && sha256sum *.so) > $out/so.sha256
  CU_DIR=$out SBF_TRACE_DIR=/tmp/unused cargo test --manifest-path svm-runner/Cargo.toml --release > $out/tests.log 2>&1
  echo "$v stories exit $? $(grep '^test result' $out/tests.log | head -1)" | tee -a $O/summary.txt
  lake build Percolator.Verify.ImplCheck.Core > $out/implcheck.log 2>&1
  echo "$v implcheck exit $?" | tee -a $O/summary.txt
}
set +e
for v in branchless inline; do
  git checkout -q Percolator
  python3 -B $W/kit/variant.py . $v
  run $v
done
# the proofs, with the branchless form
git checkout -q Percolator
python3 -B $W/kit/variant.py . branchless --proofs
git diff > $O/branchless.diff; git diff --stat
timeout 5400 lake build --wfail Percolator > $O/proofs.log 2>&1
echo "branchless lake build --wfail Percolator exit $?" | tee -a $O/summary.txt
grep -m20 -A6 '^error' $O/proofs.log
lake env lean -DwarningAsError=true scripts/AxiomAudit.lean > $O/axioms.log 2>&1
echo "branchless AxiomAudit exit $?" | tee -a $O/summary.txt
cat $O/summary.txt
