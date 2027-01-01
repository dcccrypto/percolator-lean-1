#!/usr/bin/env bash
# tree.sh ARM: percolator-lean (program modules of Core) with lean-svm main, or main with a pull request merged
set -euo pipefail
. kit/arms.sh
arm=$1
git config --global user.email ci@example.invalid; git config --global user.name ci
git clone -q https://github.com/aeyakovenko/lean-svm.git svm-$arm
( cd svm-$arm; git checkout -q $MAIN
  case $arm in m[0-9]*) git fetch -q origin pull/${arm#m}/head; git merge -q --no-edit FETCH_HEAD;; esac
  git log --oneline -3 )
git clone -q https://github.com/aeyakovenko/percolator-lean.git $arm
cd $arm; git checkout -q $PERC
mkdir -p .lake/packages
rev=$(git -C ../svm-$arm rev-parse HEAD)
git clone -q ../svm-$arm .lake/packages/lean-svm
git -C .lake/packages/lean-svm remote set-url origin https://github.com/aeyakovenko/lean-svm.git
git -C .lake/packages/lean-svm checkout -q $rev
sed -i "s/$PIN/$rev/g" lakefile.toml lake-manifest.json
s=$(date +%s)
lake build lean-svm:lean-svm Percolator.Core.Program
echo "TIME build-$arm $(( $(date +%s)-s )) s $rev $(git -C .lake/packages/lean-svm rev-parse HEAD)"
cd ..; tar -I 'zstd -T0 -3' -cf tree-$arm.tar.zst $arm; ls -la tree-$arm.tar.zst
