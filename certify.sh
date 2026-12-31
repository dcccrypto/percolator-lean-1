#!/usr/bin/env bash
# His certify-programs.sh, one program at a time so that each time is its own. MIN_GB=150 is for his machine.
set -uo pipefail
W=$GITHUB_WORKSPACE; O=$W/out; mkdir -p $O
cd $W/src
command -v /usr/bin/time >/dev/null || sudo apt-get install -y time
a=$(date +%s)
MIN_GB=4 PARALLEL=1 timeout 9000 scripts/certify-programs.sh 2>&1 | tee $O/certify.log | tail -20
b=$(date +%s)
echo "TIME certify-programs $((b-a)) s" | tee -a $O/times.txt
cp build/certify-programs/summary.txt $O/certify-summary.txt 2>/dev/null || true
tar -C build -czf $O/certify-logs.tgz certify-programs 2>/dev/null || true
