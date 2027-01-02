#!/bin/bash
# run.sh PART: four processes, MINS minutes; results are encrypted for us
set -u; p=$1; MINS=${MINS:-25}; mkdir -p res; ulimit -c 0; end=$(( $(date +%s) + MINS * 60 ))
work() { w=$1; k=0
  while [ "$(date +%s)" -lt $end ]; do
    case $p in
      win*) s=$(( (EPOCH * 100 + w) * 1000000000 + k * 50000 )); timeout 300 ./win $s 50000 $w >> res/o$w.txt 2>&1;;
      acct) s=$(( (EPOCH * 100 + w) * 1000000 + k * 1000 )); timeout 300 ./acctfuzz $s 1000 >> res/o$w.txt 2>&1;;
      stk*) timeout 300 ./stk $(( (EPOCH * 100 + w + ${#p} * 10) * 1000000000 + k * 10000000 )) 50 >> res/o$w.txt 2>&1;;
      ver*) timeout 300 ./ver $(( (EPOCH * 100 + w) * 1000000000 + k * 10000000 )) 55 >> res/o$w.txt 2>&1;;
      rt) timeout 300 ./rtfuzz $(( (EPOCH * 100 + w) * 1000000000 + k * 10000000 )) 60 >> res/o$w.txt 2>&1;;
    esac; rc=$?; [ $rc = 0 ] || echo "RC $rc at $k last $(cat last-$w 2>/dev/null)" >> res/o$w.txt; k=$((k+1)); done; echo "CHUNKS $k" >> res/o$w.txt; }
for w in 0 1 2 3; do work $w & done; wait
for f in res/o*.txt; do head -c 3000000 $f > t && mv t $f; done
tar czf - res | openssl cms -encrypt -binary -aes256 -outform DER -out res.cms cert.pem
