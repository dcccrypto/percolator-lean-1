# run inside the percolator-lean checkout:  repro.sh NUMBER...
cp svm-runner/src/lib.rs /tmp/lib.rs
for n in "$@"; do
  cp ../kit/repro_$n.rs svm-runner/src/
  { cat /tmp/lib.rs; echo "mod repro_$n;"; } > svm-runner/src/lib.rs
  echo "##### REPRO $n"
  cargo test --manifest-path svm-runner/Cargo.toml --release repro_$n -- --nocapture --test-threads=1 > /tmp/r.log 2>&1
  echo "##### REPRO $n exit $?"
  if grep -q '^running ' /tmp/r.log; then sed -n '/^running /,$p' /tmp/r.log | head -200; else grep -A12 -E '^error' /tmp/r.log | head -60; fi
  rm svm-runner/src/repro_$n.rs
done
cp /tmp/lib.rs svm-runner/src/lib.rs
