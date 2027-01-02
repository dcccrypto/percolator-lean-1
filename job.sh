#!/bin/bash
# job.sh svm TARGET... | perc | core I N
set -o pipefail
K=$(cd "$(dirname "$0")" && pwd); W=$K/w; mkdir -p $W/out; export PATH=$HOME/.elan/bin:$PATH
elan toolchain install leanprover/lean4:v4.36.0 >/dev/null 2>&1
T=$(ls -d ~/.elan/toolchains/*v4.36.0); echo "$T"
bash $K/t/build.sh $T $W/plug || exit 1
export PASSLOG_DIR=$W/out/log; mkdir -p $PASSLOG_DIR
case $1 in
svm|perc)
  mv $T/bin/lean $T/bin/lean.real
  cat > $T/bin/lean <<X
#!/bin/bash
for a in "\$@"; do case "\$a" in *.lean) exec $T/bin/lean.real --plugin=$W/plug/PassLog.so "\$@";; esac; done
exec $T/bin/lean.real "\$@"
X
  chmod +x $T/bin/lean
  if [ $1 = svm ]; then R=aeyakovenko/lean-svm; C=d17f02788cf43f42e32dea65611c64234e424b65; else R=aeyakovenko/percolator-lean; C=0135f5c79c61e004714d6f171051e82513ccda84; fi
  git clone -q https://github.com/$R $W/src && cd $W/src && git checkout -q $C || exit 1
  if [ $1 = svm ]; then export LEAN_NUM_THREADS=2; timeout 320m lake build ${@:2} 2>&1 | tail -60 > $W/out/build.txt; else lake build Percolator lean-svm:lean-svm 2>&1 | tail -40 > $W/out/build.txt; fi; echo "rc $?" >> $W/out/build.txt
  find . -name '*.olean' | sed 's,.*/lib/lean/,,' | sort > $W/out/oleans.txt
  find . -name '*.lean' -not -path './.lake/build/*' | sort > $W/out/sources.txt;;
core)
  S=$T/src/lean; cd $S
  { find Init Std Lean LeanExport -name '*.lean'; ls Init.lean Std.lean Lean.lean LeanChecker.lean LeanIR.lean Leanc.lean LeanExport.lean; } | sort -u | awk -v i=$2 -v n=$3 'NR%n==i' > $W/list
  one() { o=$(timeout 1500 $T/bin/lean --plugin=$W/plug/PassLog.so -R $S $S/$1 2>&1 | head -c 600); r=${PIPESTATUS[0]}; echo "$1 rc=$r ${o//$'\n'/ }"; }
  export -f one; export T W S
  xargs -P 4 -I{} bash -c 'one {}' < $W/list > $W/out/core.txt
  if [ $2 = 0 ]; then cd $S/lake; find . -name '*.lean' | sed 's,^\./,,' | sort > $W/out/lake-list.txt
    for f in $(cat $W/out/lake-list.txt); do o=$(timeout 600 $T/bin/lean --plugin=$W/plug/PassLog.so -R $S/lake $f 2>&1 | head -c 600); echo "lake/$f ${o//$'\n'/ }"; done >> $W/out/core.txt; fi;;
esac
ls $PASSLOG_DIR | wc -l
