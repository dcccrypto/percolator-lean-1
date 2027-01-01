#!/usr/bin/env bash
# build.sh ARM: percolator-lean with lean-svm at that commit; compiler and program modules only
set -euo pipefail
. kit/arms.sh
arm=$1
git clone -q https://github.com/aeyakovenko/percolator-lean.git $arm
cd $arm
git checkout -q $PERC
full=$(git ls-remote https://github.com/aeyakovenko/lean-svm.git | awk -v r="${REV[$arm]}" 'index($1,r)==1{print $1; exit}')
[ ${#REV[$arm]} = 40 ] && full=${REV[$arm]}
[ -n "$full" ] || { git clone -q --bare https://github.com/aeyakovenko/lean-svm.git /tmp/ls.git; full=$(git -C /tmp/ls.git rev-parse ${REV[$arm]}); }
sed -i "s/${REV[pin]}/$full/g" lakefile.toml lake-manifest.json
s=$(date +%s)
lake build lean-svm:lean-svm $(awk '{print $1}' <<<"$PROGRAMS")
echo "TIME build-$arm $(( $(date +%s)-s )) s $full"
git -C .lake/packages/lean-svm rev-parse HEAD
cd ..
tar -I 'zstd -T0 -3' -cf tree-$arm.tar.zst $arm
ls -la tree-$arm.tar.zst
