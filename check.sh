#!/usr/bin/env bash
# one part of his suite; together the parts are scripts/build-and-test.sh, check-certify-kernel.sh, check-certify-examples.sh, cargo test
set -euo pipefail
cd svm
case $1 in
  build-and-test) ./scripts/build-and-test.sh ;;
  certify-examples) ./scripts/check-certify-examples.sh ;;
  vm-tests) cargo test --manifest-path svm-runner/Cargo.toml --release --no-fail-fast ;;
  kernel-*) # shard K of 4: each program of the script goes to exactly one shard, all other checks run in every shard
    python3 -I ../kit/shard.py scripts/check-certify-kernel.sh ${1#kernel-} scripts/check-certify-kernel.sh
    MIN_GB=6 PARALLEL=2 bash scripts/check-certify-kernel.sh ;;
esac
