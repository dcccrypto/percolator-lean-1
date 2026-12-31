#!/bin/bash
# run.sh: every test module of .recheck by itself, on the programs in build/
mkdir -p out
for f in .recheck/*.rs; do
  m=$(basename $f .rs); cp $f svm-runner/src/$m.rs; echo "mod $m;" >> svm-runner/src/lib.rs
  cargo test --manifest-path svm-runner/Cargo.toml --release --lib -- "$m::" --test-threads=1 --nocapture > out/$m.log 2>&1; rc=$?
  echo "################ $m exit $rc"
  grep -E "^error|^test .*(ok|FAILED)$|\.\.\. |panicked|^test result|^\[|^ +\[" -A2 out/$m.log | grep -vE "RUST_BACKTRACE|^--$" | cut -c1-300 | head -60
  git checkout -q svm-runner/src/lib.rs; rm svm-runner/src/$m.rs
done
