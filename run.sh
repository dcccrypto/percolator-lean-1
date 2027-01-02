#!/bin/bash
# run.sh JOB FAMILY: four processes, MINS minutes of batches; the results are encrypted for us. FAMILY: plain, big or query
set -uo pipefail; R=$PWD; cd svm; mkdir -p Gen .lake/build/lib/lean/Gen $R/res; end=$(( $(date +%s) + MINS * 60 ))
lean() { timeout 400 lake env lean -o .lake/build/lib/lean/Gen/$b.olean Gen/$b.lean > $d/e.txt 2>&1; }
work() { w=$1; k=0; lost=0; o=$R/res/o$w.txt
  while [ "$(date +%s)" -lt $end ]; do
    s=$(( EPOCH * 1000000 + $2 * 10000 + w * 1000 + k )); b=B$s; d=$R/w$w; rm -rf $d; mkdir -p $d
    case $3 in query) python3 $R/kit/genq.py $s 40 $b $d/$b.lean $d/cases;; big) python3 $R/kit/gen.py $s 40 $b $d/$b.lean $d/cases big;; *) python3 $R/kit/gen.py $s 40 $b $d/$b.lean $d/cases;; esac
    cp $d/$b.lean Gen/; ok=1; lean || { python3 $R/kit/drop.py $d/$b.lean $d/e.txt >> $o; cp $d/$b.lean Gen/; lean || ok=0; }
    if [ $ok = 1 ]; then
      timeout 900 .lake/build/bin/lane Gen.$b $d/$b.lean.names $d/cases $d > $d/log 2> $d/err || echo "RC $? batch $s $(tail -c 300 $d/err)" >> $o
      echo "BATCH $s" >> $o; timeout 300 $R/diff $d/log $d/cases $d > $d/sum 2>&1 || echo "RC $? diff $s" >> $o
      cat $d/sum >> $o; grep -E '^C \S+ cert' $d/log | cut -c1-260 >> $R/res/c$w.txt
      for p in $(grep '^DIFF' $d/sum | grep -oE "p${s}_[0-9]+" | sort -u | head -8); do mkdir -p $R/res/p; cp $d/$b.lean $R/res/p/; cp $d/cases $R/res/p/$b.cases; cp $d/$p.*.so $R/res/p/; grep -E " $p " $d/log > $R/res/p/$p.log; done
    else lost=$((lost+1)); echo "ELAB $s $(head -c 700 $d/e.txt | tr '\n' '~')" >> $o; [ $k -gt 2 ] || [ $lost -lt 3 ] || { echo "three batches lost: $(head -c 500 $d/e.txt)"; touch $R/bad; return; }; fi
    rm -f .lake/build/lib/lean/Gen/$b.olean Gen/$b.lean; k=$((k+1)); done; echo "CHUNKS $k" >> $o; }
for w in ${WORKERS:-0 1 2 3}; do work $w $1 $2 & done; wait; cd $R
grep -h "^SUM\|^BATCH" res/o*.txt | tail -4; du -sm res; tar czf - res | openssl cms -encrypt -binary -aes256 -outform DER -out res.cms kit/cert.pem; [ ! -e bad ]
