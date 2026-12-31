#!/bin/bash
# faults.sh: the flag-join example on main, whole output to a file first
cp .recheck/FlagJoin.lean Examples/
lake build lean-svm LeanSVM LeanSVM.Compiler.CertKernel > b.log 2>&1 || tail -30 b.log
lake env lean -Dlinter.unusedSimpArgs=false Examples/FlagJoin.lean > flag.log 2>&1; echo "exit $?"
grep -nE "error|values differ|PANIC" -A4 flag.log | cut -c1-300 | head -60; echo "lines $(wc -l < flag.log)"
