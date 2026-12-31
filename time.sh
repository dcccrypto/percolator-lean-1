#!/usr/bin/env bash
# Wall time of his own scripts and of lake build after a one-line change. One machine, one thing at a time.
set -uo pipefail
W=$GITHUB_WORKSPACE; S=$W/src; O=$W/out; mkdir -p $O
cd $S
nproc; lscpu | grep 'Model name'; free -g
stamp() { while IFS= read -r l; do printf '%(%s)T %s\n' -1 "$l"; done; }
t() { # name command...
  local name=$1; shift
  local a=$(date +%s.%N)
  "$@" 2>&1 | stamp > $O/$name.log; local rc=${PIPESTATUS[0]}
  local b=$(date +%s.%N)
  awk -v n="$name" -v a="$a" -v b="$b" -v r="$rc" 'BEGIN{printf "TIME %s %.1f s rc=%d\n", n, b-a, r}' | tee -a $O/times.txt
}
# fetching the dependency is not part of any number
lake env true > /dev/null
t cold-lake-build lake build -v --wfail Percolator
t noop-lake-build lake build --wfail Percolator
edit() { # name file line
  cp "$2" /tmp/keep
  printf '\n%s\n' "$3" >> "$2"
  t "$1" lake build -v --wfail Percolator
  cp /tmp/keep "$2"
  t "$1-back" lake build --wfail Percolator
}
for i in 1 2; do
  edit comment-settle-$i Percolator/Core/Impl/Settle.lean "-- probe $i"
  edit def-settle-$i Percolator/Core/Impl/Settle.lean "def perfProbeSettle$i : Nat := 1"
  edit def-trade-$i Percolator/Core/Impl/Trade.lean "def perfProbeTrade$i : Nat := 1"
  edit def-propamm-$i Percolator/PropAmm/Impl/Quote.lean "def perfProbeQuote$i : Nat := 1"
done
git status --short
t build-and-test ./scripts/build-and-test.sh
grep -E '^TIME' $O/times.txt
(cd build && sha256sum *.so) | tee $O/so.sha256
mkdir -p $O/so && cp build/*.so $O/so/
for i in 1 2 3; do t svm-runner-tests-$i cargo test --manifest-path svm-runner/Cargo.toml --release; done
