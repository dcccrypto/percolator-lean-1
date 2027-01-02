#!/usr/bin/env bash
# the commit under test over a built tree of an older main (lake rebuilds what differs)
set -euo pipefail
. kit/sha.sh
for i in 1 2 3 4; do gh run download 53292146867 -R "$GITHUB_REPOSITORY" -n svm-new && break; sleep 20; done
tar -I zstd -xf svm.tar.zst; rm svm.tar.zst
cd svm; git fetch -q https://github.com/dcccrypto/lean-svm.git $new; git checkout -q -f FETCH_HEAD; git log -1 --format=%H; git status --short | head -5; df -h . | tail -1
