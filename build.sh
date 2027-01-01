#!/usr/bin/env bash
# build.sh ARM: percolator-lean with lean-svm at that commit; compiler and program modules only
set -euo pipefail
. kit/arms.sh
arm=$1
git clone -q https://github.com/aeyakovenko/percolator-lean.git $arm
cd $arm
git checkout -q $PERC
full=${REV[$arm]}
sed -i "s/${REV[pin]}/$full/g" lakefile.toml lake-manifest.json
s=$(date +%s)
lake build lean-svm:lean-svm $(awk '{print $1}' <<<"$PROGRAMS")
echo "TIME build-$arm $(( $(date +%s)-s )) s $full"
git -C .lake/packages/lean-svm rev-parse HEAD
cd ..
tar -I 'zstd -T0 -3' -cf tree-$arm.tar.zst $arm
ls -la tree-$arm.tar.zst
