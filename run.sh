#!/usr/bin/env bash
# run.sh ID...: builds each variant on top of the warm tree, in its own overlay
set -u
W=$PWD/w; mkdir -p out
for id in "$@"; do
  o=/mnt/o-$id; sudo mkdir -p $o/u $o/k $o/m; sudo chown -R $USER $o
  sudo mount -t overlay overlay -o lowerdir=$W,upperdir=$o/u,workdir=$o/k $o/m
  python3 -B v.py $id $o/m >out/$id.apply 2>&1 || { echo "$id NOT APPLIED" >>out/summary; sudo umount $o/m; continue; }
  s=$(date +%s)
  ( cd $o/m && timeout 7200 lake build Percolator ) >out/$id.log 2>&1; r=$?
  a=-
  if [ $r = 0 ]; then ( cd $o/m && lake env lean -DwarningAsError=true scripts/AxiomAudit.lean ) >out/$id.audit 2>&1; a=$?; fi
  echo "$id build=$r audit=$a secs=$(( $(date +%s)-s ))" >>out/summary
  sudo umount $o/m; sudo rm -rf $o
done
