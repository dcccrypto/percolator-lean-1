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
mkdir -p build
cp $W/have/*.so build/
awk "/<<'EOF'\$/{f=1;next} /^EOF\$/{f=0} f" scripts/build-and-test.sh | grep -E "build/(buffer_pools|governance_module|incentives_module|test_matcher)\.so" > $W/cmds
test "$(wc -l < $W/cmds)" = 4
/usr/bin/time -f 'lake build of 4 modules: %es %MkB' lake build $(awk '{print $2}' $W/cmds) lean-svm:lean-svm 2>&1 | tail -40
d=$PWD/.lake/packages/lean-svm/.lake/build
while read -r line; do
  echo "== $line"
  LEAN_PATH="$d/lib/lean:.lake/build/lib/lean" /usr/bin/time -f '%es %MkB' "$d/bin/lean-svm" $line < /dev/null | tail -3
done < $W/cmds
python3 -B scripts/check_certified_artifacts.py --check-build-dir build
(cd build && sha256sum *.so) | tee $O/cu/so.sha256
cp build/*.so $O/cu/
CU_DIR=$O/cu SBF_TRACE_DIR=/tmp/unused cargo test --manifest-path svm-runner/Cargo.toml --release 2>&1 | tail -60 | tee $O/cu/tests.log
wc -l $O/cu/tx.jsonl $O/cu/programs.txt
ls $O/cu/pcs | wc -l
