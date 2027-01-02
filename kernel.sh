#!/usr/bin/env bash
# his check-certify-kernel.sh, with every SHARDS-th of the programs; all that is not `passes` or `refused` runs in each part
set -euo pipefail
cd svm
python3 - <<'P'
s=open('scripts/check-certify-kernel.sh').read()
a='start() {\n'; assert s.count(a)==1
s=s.replace(a,a+'  cnt=$((${cnt:-0} + 1)); [ $((cnt % SHARDS)) = "$SHARD" ] || return 0\n  ran=$((${ran:-0} + 1))\n')
a='echo "all programs: OK"'; assert s.count(a)==1
s=s.replace(a,'echo "part $SHARD of $SHARDS: $ran of $cnt programs: OK"')
open('/tmp/part.sh','w').write(s)
P
MIN_GB=6 PARALLEL=2 bash ../kit/cap.sh bash /tmp/part.sh
