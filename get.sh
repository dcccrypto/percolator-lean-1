#!/usr/bin/env bash
# the prebuilt tree, moved to the commit under test
set -euo pipefail
. kit/vars.sh
for i in $(seq 120); do gh run download $TREE_RUN -R "$GITHUB_REPOSITORY" -n $TREE && break; sleep 30; done
tar -I zstd -xf svm.tar.zst && rm svm.tar.zst
cd svm && git fetch -q https://github.com/dcccrypto/lean-svm.git $REV && git checkout -q -f FETCH_HEAD && git log -1 --format=%H
mkdir -p ../out
