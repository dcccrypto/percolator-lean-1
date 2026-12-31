#!/usr/bin/env bash
# Compute units of real calls (prof::profile) and his own tests, with each set of programs.
set -uo pipefail
ROOT=$PWD
cp prof.rs p/svm-runner/src/prof.rs
python3 - <<'PY' || exit 1
lib = 'p/svm-runner/src/lib.rs'
s = open(lib).read()
assert 'mod world;\n' in s
open(lib, 'w').write(s.replace('mod world;\n', 'mod world;\nmod prof;\n', 1))
toml = 'p/svm-runner/Cargo.toml'
s = open(toml).read()
assert 'litesvm = "0.18.2"' in s
s = s.replace('litesvm = "0.18.2"', 'litesvm = { version = "0.18.2", features = ["register-tracing"] }')
s = s.replace('[dependencies]\n', '[dependencies]\nsolana-program-runtime = "=4.3.2"\nsolana-svm-transaction = "=5.0.0"\nsolana-transaction-context = "=4.3.2"\n')
open(toml, 'w').write(s)
PY
rc=0
for v in base c272 c282 both; do
  [ -d "elfs/$v" ] || { echo "$v: no programs"; rc=1; continue; }
  rm -rf p/build; cp -r "elfs/$v" p/build; mkdir -p "out/prof-$v"
  echo "=== $v $(date +%T)"
  PROF_OUT="$ROOT/out/prof-$v" SBF_TRACE_DIR=/tmp/none cargo test --release --manifest-path p/svm-runner/Cargo.toml \
    prof::profile -- --nocapture --exact > "out/prof-$v.log" 2>&1 || { echo "$v: profile FAILED"; grep -E "^error|panicked" -A6 "out/prof-$v.log" | head -30; rc=1; }
  grep -o 'PROF [a-z0-9_]*: [0-9]* CU' "out/prof-$v.log" | sed "s/^PROF/CU $v/"
  cargo test --release --manifest-path p/svm-runner/Cargo.toml --no-fail-fast -- --skip prof:: > "out/tests-$v.log" 2>&1
  t=$?; echo "TESTS $v exit $t"; grep -E "^test result|FAILED|panicked" "out/tests-$v.log" | head -20; [ $t = 0 ] || rc=1
done
exit $rc
