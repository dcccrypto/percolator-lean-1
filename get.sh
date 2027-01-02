#!/usr/bin/env bash
# the prebuilt tree, moved to the commit under test
set -euo pipefail
. kit/vars.sh
for i in $(seq 120); do gh run download $TREE_RUN -R "$GITHUB_REPOSITORY" -n $TREE && break; sleep 30; done
tar -I zstd -xf svm.tar.zst && rm svm.tar.zst
cd svm && git fetch -q https://github.com/dcccrypto/lean-svm.git $REV && git checkout -q -f FETCH_HEAD && git log -1 --format=%H
mkdir -p ../out
# modules that an earlier run of this kit has built; lake checks them by hash and builds again what differs
if [ -n "${WARM_RUN:-}" ] && gh run download $WARM_RUN -R "$GITHUB_REPOSITORY" -n out-proof -D ../warm; then
  [ -f ../warm/built.tar.zst ] && tar -I zstd -xf ../warm/built.tar.zst
fi
touch ../stamp
