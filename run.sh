#!/bin/bash
# run.sh JOB: four processes, MINS minutes of batches of 40 programs; the results are encrypted for us
set -uo pipefail; R=$PWD; cd svm; mkdir -p Gen $R/res; end=$(( $(date +%s) + MINS * 60 ))
work() { w=$1; k=0; o=$R/res/o$w.txt
  while [ "$(date +%s)" -lt $end ]; do
    s=$(( EPOCH * 1000000 + $2 * 10000 + w * 1000 + k )); b=B$s; d=$R/w$w; rm -rf $d; mkdir -p $d
    python3 $R/kit/gen.py $s 40 $b $d/$b.lean $d/cases ${BIG:-}
    if timeout 400 lake env lean -o .lake/build/lib/lean/Gen/$b.olean $d/$b.lean > $d/e.txt 2>&1; then
      timeout 900 .lake/build/bin/lane Gen.$b $d/$b.lean.names $d/cases $d > $d/log 2> $d/err || echo "RC $? batch $s $(tail -c 300 $d/err)" >> $o
      echo "BATCH $s" >> $o; timeout 300 $R/diff $d/log $d/cases $d > $d/sum 2>&1 || echo "RC $? diff $s" >> $o
      cat $d/sum >> $o; grep -E '^C \S+ cert' $d/log | cut -c1-260 >> $R/res/c$w.txt
      for p in $(grep '^DIFF' $d/sum | grep -oE "p${s}_[0-9]+" | sort -u | head -8); do mkdir -p $R/res/p; cp $d/$b.lean $d/cases $R/res/p/ 2>/dev/null; mv $R/res/p/cases $R/res/p/$b.cases; cp $d/$p.*.so $R/res/p/; grep -E " $p " $d/log > $R/res/p/$p.log; done
    else echo "ELAB $s $(grep -A6 error $d/e.txt | head -12 | tr '\n' '~' | cut -c1-700)" >> $o; fi
    rm -f .lake/build/lib/lean/Gen/$b.olean; k=$((k+1)); done; echo "CHUNKS $k" >> $o; }
for w in 0 1 2 3; do work $w $1 & done; wait; cd $R
du -sm res; head -c 80000000 <(tar czf - res) | openssl cms -encrypt -binary -aes256 -outform DER -out res.cms kit/cert.pem
