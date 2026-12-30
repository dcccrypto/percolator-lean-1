mkdir -p out; cd svm; O=$PWD/../out
/usr/bin/time -v bash scripts/check-certify-kernel.sh 2>&1 | python3 -u ../perf/stamp.py > $O/kernel.log
grep -E 'kernel-proof PASS|refused: OK|Elapsed|Exit' $O/kernel.log | cut -c1-120
mkdir -p $O/certs; for d in .lake/build/cert-cache/*/*/; do n=$(basename $d); mkdir -p $O/certs/$n; cp $d*.lean $O/certs/$n/; done
sudo apt-get install -y -q linux-tools-common linux-tools-$(uname -r) >/dev/null 2>&1; sudo sysctl -q kernel.perf_event_paranoid=-1 kernel.kptr_restrict=0
export LP=$(lake env printenv LEAN_PATH) LEAN=$(lake env sh -c 'command -v lean'); lake env sh -c 'readlink -f $(command -v lean); lean --print-prefix'
B=$(lake env lean --print-prefix)/bin/lean
# one process, imports only, then six certificates with Lean's profile
printf 'import LeanSVM.Compiler.CertImports\n' > /tmp/imp.lean; LEAN_PATH=$LP /usr/bin/time -f 'imports only: %e s wall %U user %M KB' $B /tmp/imp.lean 2>&1 | tee $O/imports.txt
for d in .lake/build/cert-cache/*/*/; do n=$(basename $d); [ $(ls $d*.lean | wc -l) = 1 ] || continue; case $n in *eightNoClock*|*returnDataEntry*|*joinEntry*|*helperCertFixture*|*logEntry*|*redeem*|*signedEntry*|*miniMatcher*) ;; *) continue;; esac
 f=$(ls $d*.lean); LEAN_PATH=$d:$LP /usr/bin/time -f "$n: %e s wall %U user %S sys %M KB" $B -Dprofiler=true -Dprofiler.threshold=100 $f > $O/$n.prof 2> $O/$n.time; tail -1 $O/$n.time
 LEAN_PATH=$d:$LP LEAN_NUM_THREADS=1 perf record -F 99 -g -o /tmp/p.data $B $f > /dev/null 2>&1; perf report -i /tmp/p.data --no-children -g none --stdio 2>/dev/null | head -60 > $O/$n.perf; perf report -i /tmp/p.data --children -g none --stdio 2>/dev/null | head -120 > $O/$n.perfch; done
exit 0
