#!/bin/bash
# compare.sh OLD NEW: CU, his tests, old against new, planted faults. One directory out/cmp-* for each step.
set -uo pipefail
R=$PWD; X=${X:-}; rm -rf elfs; mkdir -p elfs out build; mkdir elfs/old elfs/new; cp "$1"/*.so elfs/old/; cp "$2"/*.so elfs/new/
sha256sum elfs/*/*.so | tee out/sums$X; [ "$(ls elfs/old/*.so | wc -l)" -ge 9 ] && [ "$(ls elfs/new/*.so | wc -l)" -ge 9 ] || { echo "programs missing"; exit 1; }
cp elfs/old/*.so build/; cd svm-runner; bad=0
cargo test --release --no-run || exit 1
SKIP="--skip elf_diff::"; mkdir -p ../out/cmp-prof$X
for v in old new; do
  mkdir -p ../out/cmp-prof$X/$v
  PROF_OUT=$R/out/cmp-prof$X/$v SBF_TRACE_DIR=/tmp/none ELF_DIR=$R/elfs/$v cargo test --release profile -- --nocapture --exact prof::profile > ../out/cmp-prof$X/$v.log 2>&1 || bad=1
  grep PROF ../out/cmp-prof$X/$v.log; cp ../elfs/$v/*.so ../build/
  cargo test --release -- --test-threads=4 --skip prof:: $SKIP --skip twin_walk:: > ../out/cmp-prof$X/tests-$v.log 2>&1 || bad=1
  grep "test result" ../out/cmp-prof$X/tests-$v.log
done
cp ../elfs/old/*.so ../build/
one() { # name, environment..., -- arguments of the test binary
  local d=$R/out/cmp-$1$X; shift; mkdir -p $d
  env TWIN_OUT=$d/twin.txt "$@" > $d/log 2>&1 || { bad=1; echo "FAILED $d"; }
  grep 'WALK\|test result\|TWIN DIFF\|random steps\|FAILED' $d/log | cut -c1-300 | head -20
  awk '{C+=$3; W+=$4; X+=$7; U+=$8} END {print "ALL", C, W, "crashed", X, "out of units", U}' $d/twin.txt
}
one tests TWIN=20 cargo test --release -- --nocapture --skip prof:: $SKIP --skip twin_walk::
for i in 0 1 2; do one walk$i SEED=2$i TWIN=25 STEPS=5000 cargo test --release walk -- --nocapture $SKIP; done
for i in 3 4 5; do one big$i SCALE=3000 SEED=2$i TWIN=25 STEPS=5000 cargo test --release walk -- --nocapture $SKIP; done
[ "${FAULTS:-1}" = 1 ] || exit $bad
mkdir -p ../out/cmp-fault; (cd ../scripts; python3 -B plant.py ../elfs/new/percolator.so ../bads) | tee ../out/cmp-fault/plant.txt
for f in $(ls ../bads); do for scale in 1 3000; do
  rm -rf ../bad; mkdir ../bad; cp ../elfs/new/*.so ../bad/; cp ../bads/$f ../bad/percolator.so
  SCALE=$scale NEW_ELFS=$R/bad TWIN_OUT=/dev/null TWIN=25 STEPS=1200 timeout 600 cargo test --release walk -- --nocapture $SKIP > ../out/cmp-fault/$f.$scale.log 2>&1 || true
  echo "FAULT $f x$scale differs $(grep -c 'TWIN DIFFERS' ../out/cmp-fault/$f.$scale.log)" | tee -a ../out/cmp-fault/faults.txt
done; done
exit $bad
