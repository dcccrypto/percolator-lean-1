#!/usr/bin/env bash
set -euo pipefail
cd svm
case $1 in
  build-and-test) ./scripts/build-and-test.sh ;;
  kernel-proof) MIN_GB=6 PARALLEL=2 ./scripts/check-certify-kernel.sh ;;
  certify-examples) ./scripts/check-certify-examples.sh ;;
  vm-tests) cargo test --manifest-path svm-runner/Cargo.toml --release --no-fail-fast ;;
esac
