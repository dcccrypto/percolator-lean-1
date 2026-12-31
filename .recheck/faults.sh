#!/bin/bash
# faults.sh: each repro of an open item on main, one by one
cp .recheck/*.lean Examples/; cp .recheck/*.rs svm-runner/tests/
lake build lean-svm
for m in StrayLoads CallsVerify BurnTally ModelGaps SystemTransferZero; do echo "################ build Examples.$m"; lake build Examples.$m 2>&1 | grep -E "^error|^✖" -A10 | head -40; done
lake build LeanSVM.Compiler.CertKernel LeanSVM.Verify.Harness LeanSVM.Verify.TokenRule LeanSVM.Verify.EndAccepted 2>&1 | tail -3
for t in stray_loads lddw_second_slot calls_verify system_transfer_zero; do
  echo "################ test $t"
  cargo test --release --manifest-path svm-runner/Cargo.toml --test $t -- --test-threads=1 --nocapture > $t.log 2>&1; echo "exit $?"
  grep -E "^error|^test |panicked|^test result|OK|FAIL|burn|Burn|differ|refus|succe" -i $t.log | grep -v Compiling | cut -c1-300 | head -70
done
echo "################ CallsVerifyModel"; lake env lean --run Examples/CallsVerifyModel.lean 2>&1 | cut -c1-300 | head -60
echo "################ FlagJoin"; lake env lean Examples/FlagJoin.lean 2>&1 | cut -c1-200 | head -30; echo "exit ${PIPESTATUS[0]}"
