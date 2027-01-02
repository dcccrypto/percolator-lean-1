cd svm
lake build LeanSVM.Compiler.MeaningNodes LeanSVM.Compiler.MeaningGen LeanSVM.Compiler.LowerStackCellTest lean-svm 2>&1 | tee ../out/build.log | grep -v "^ℹ\|^✔\|Hygiene" | tail -150
[ ${PIPESTATUS[0]} = 0 ] || exit 1
sys=LeanSVM.Svm.CertSyscallProg
lake build $sys > ../out/prog.log 2>&1 || { tail -50 ../out/prog.log; exit 1; }
rc=0
for e in logUnitsEntry log64Entry; do
  timeout 1800 lake env .lake/build/bin/lean-svm certify $sys $sys.$e --kernel-proof > ../out/$e.log 2>&1 || rc=1; tail -60 ../out/$e.log | cut -c1-600; done
exit $rc
