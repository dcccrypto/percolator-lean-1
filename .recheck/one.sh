#!/bin/bash
# one.sh: every lean-svm row, one after the other on one runner, in one tree so that builds are reused.
# Run inside a full clone of dcccrypto/lean-svm; .recheck/ and shas.txt (NAME SHA kernel|no) lie beside it.
R=$PWD/../.recheck
flag() { # LABEL
  cp "$R/FlagJoin.lean" Examples/FlagJoin.lean
  lake build lean-svm LeanSVM LeanSVM.Compiler.CertKernel > b.log 2>&1 || tail -20 b.log
  lake env lean -Dlinter.unusedSimpArgs=false Examples/FlagJoin.lean > flag.log 2>&1
  echo "FLAG $1 exit $?"; grep -E -A6 "error|values differ|PANIC" flag.log | cut -c1-250 | head -30
  rm Examples/FlagJoin.lean
}
while read -r name sha kernel; do
  echo "::group::$name $sha"
  git checkout -q -f "$sha" && git clean -qfd -e .lake
  [ "$name" = main ] && flag main
  [ "$name" = 283-flag-join ] && flag repaired
  ./scripts/build-and-test.sh > all.log 2>&1; a=$?
  grep -E "^===|^error|^✖|FAIL|panicked" all.log | cut -c1-300 | tail -25
  cargo test --release --manifest-path svm-runner/Cargo.toml --no-fail-fast > t.log 2>&1; t=$?
  grep -E "^test result|FAILED|panicked|^error|^    [a-z_0-9:]+$" t.log | cut -c1-200 | head -60
  k=-
  if [ "$kernel" = kernel ]; then
    ./scripts/check-certify-kernel.sh > k.log 2>&1; k=$?
    grep -E "FAIL|^error" k.log | cut -c1-200 | head; echo "kernel PASS lines $(grep -c 'kernel-proof PASS' k.log)"
  fi
  echo "::endgroup::"
  echo "RESULT $name ${sha:0:8} build-and-test=$a vm-tests=$t kernel=$k"
done < "$R/shas.txt"
