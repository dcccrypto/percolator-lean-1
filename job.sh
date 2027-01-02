#!/usr/bin/env bash
set -euo pipefail
case $1 in
  pair) bash kit/prep.sh; bash kit/pair.sh $2 $3 $4 ;;
  tamper) bash kit/prep.sh; bash kit/tamper.sh $2 ;;
  kernel) bash kit/prep.sh; SHARDS=6 SHARD=$2 bash kit/kernel.sh ;;
  elf) bash kit/prep.sh; bash kit/elf.sh ;;
  prop) bash kit/prop.sh $2 ;;
  build-and-test) bash kit/prep.sh
    mkdir -p $HOME/.cache/solana/v1.58/platform-tools
    curl -sSfL https://github.com/anza-xyz/platform-tools/releases/download/v1.58/platform-tools-linux-x86_64.tar.bz2 | tar -xj -C $HOME/.cache/solana/v1.58/platform-tools
    cd svm; ./scripts/build-and-test.sh ;;
esac
