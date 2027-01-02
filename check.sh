#!/usr/bin/env bash
set -euo pipefail
cd svm
case $1 in
  build-and-test) ./scripts/build-and-test.sh ;;
  certify-examples) ./scripts/check-certify-examples.sh ;;
  vm-tests) cargo test --manifest-path svm-runner/Cargo.toml --release --no-fail-fast ;;
  elf) cd ..; bash kit/elf.sh ;;
  kernel-*) cd ..; SHARDS=8 SHARD=${1#kernel-} bash kit/kernel.sh ;;
esac
