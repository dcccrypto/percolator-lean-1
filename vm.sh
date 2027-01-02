#!/usr/bin/env bash
# vm.sh ARM: his programs as build-and-test.sh compiles them, and his stories on the virtual machine
set -uo pipefail
. kit/sha.sh; O=$PWD/out; mkdir -p $O; cd $1; mkdir -p build
sed -n '/^build Percolator\|^build Examples/p' scripts/build-and-test.sh > /tmp/lines
xargs -P 2 -L 1 bash -c 'lake env '$BIN' "$@" > /tmp/$(basename $5).log 2>&1 && echo "OK $5" || { echo "FAIL $5"; tail -5 /tmp/$(basename $5).log; }' _ < /tmp/lines | tee $O/certify.txt
ls -l build/*.so | awk '{print $5,$9}' | tee $O/sizes.txt; sha256sum build/*.so > $O/sha.txt
python3 -B scripts/check_certified_artifacts.py --check-build-dir build 2>&1 | tail -15 | tee $O/artifacts.txt
cargo test --manifest-path svm-runner/Cargo.toml --release --no-fail-fast -- --nocapture > $O/vm.log 2>&1; echo "vm rc=$?" | tee $O/vm.txt
grep -a "^test result\|FAILED\|failed" $O/vm.log | sort | uniq -c | sort -rn | head -60 | tee -a $O/vm.txt
cp build/*.so $O/
