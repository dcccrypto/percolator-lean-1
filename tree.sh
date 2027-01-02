#!/bin/bash
# tree.sh REF PLANT: the built tree at REF, with our tool in it
set -euo pipefail; R=$PWD; git config --global user.name x; git config --global user.email x@users.noreply.github.com
for i in 1 2 3; do gh run download 53278461218 -R "$GITHUB_REPOSITORY" -n svm-new && break; sleep 20; done
tar -I zstd -xf svm.tar.zst; rm svm.tar.zst; cd svm
git fetch -q https://github.com/aeyakovenko/lean-svm.git $1; git checkout -q -f FETCH_HEAD; git log --oneline -1
[ "$2" = 0 ] || python3 $R/kit/plant.py
cat $R/kit/lake.add >> lakefile.toml; cp $R/kit/Lane.lean .; mkdir -p Gen
s=$SECONDS; lake build LeanSVM lane > $R/build.log 2>&1 || { grep -a error -A12 $R/build.log | head -60; exit 1; }; echo "built in $((SECONDS-s)) s"; mkdir -p .lake/build/lib/lean/Gen; df -h / | tail -1
