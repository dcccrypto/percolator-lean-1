#!/usr/bin/env bash
# the commit under test over the built trees of an older main and of our last head (lake rebuilds what differs)
set -euo pipefail
. kit/sha.sh
get() { for i in 1 2 3 4; do gh run download "$1" -R "$GITHUB_REPOSITORY" -n "$2" && return 0; sleep 20; done; return 1; }
get 53227455439 svm-main; tar -I zstd -xf svm.tar.zst; rm svm.tar.zst
get 53266964236 ptree-new; tar -I zstd -xf tree-new.tar.zst new/.lake/packages/lean-svm/.lake/build; rm tree-new.tar.zst
cp -a new/.lake/packages/lean-svm/.lake/build/. svm/.lake/build/; rm -rf new
cd svm; git fetch -q https://github.com/dcccrypto/lean-svm.git $new; git checkout -q -f FETCH_HEAD; git log -1 --format=%H; git status --short | head -5; df -h . | tail -1
