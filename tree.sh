#!/usr/bin/env bash
# tree.sh ARM: the nine programs of percolator-lean, built with lean-svm at that commit
set -euo pipefail
. kit/sha.sh
arm=$1 rev=${!1}
git clone -q https://github.com/aeyakovenko/percolator-lean.git $arm; cd $arm; git checkout -q $PERC
mkdir -p .lake/packages; git clone -q https://github.com/dcccrypto/lean-svm.git .lake/packages/lean-svm
git -C .lake/packages/lean-svm checkout -q $rev
git -C .lake/packages/lean-svm remote set-url origin https://github.com/aeyakovenko/lean-svm.git
sed -i "s/$PIN/$rev/g" lakefile.toml lake-manifest.json
s=$(date +%s); lake build lean-svm:lean-svm $(awk '{print $1}' ../kit/programs.txt) Percolator.TestMatcher Examples.Noop
echo "TIME $arm $(( $(date +%s)-s )) s $(git -C .lake/packages/lean-svm rev-parse HEAD)"
cd ..; tar -I 'zstd -T0 -3' -cf tree-$arm.tar.zst $arm
