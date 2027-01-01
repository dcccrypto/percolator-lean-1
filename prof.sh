#!/usr/bin/env bash
# where the CPU time of Core's `certify` goes, on the newest commit
set -uo pipefail
. kit/arms.sh
O=$PWD/out; mkdir -p $O
sudo apt-get install -y linux-tools-common linux-tools-$(uname -r) >/dev/null 2>&1
sudo sysctl -w kernel.perf_event_paranoid=-1 kernel.kptr_restrict=0
cd main
for what in certify build; do
  a=(certify); [ $what = build ] && a=(build)
  x=(); [ $what = build ] && x=(-o /tmp/c.so --certify)
  lake env perf record -F 99 -g --call-graph fp -o /tmp/p.$what $BIN $a Percolator.Core.Program Percolator.Core.program "${x[@]}" > $O/$what.log 2>&1
  perf report -i /tmp/p.$what --no-children --percent-limit 0.4 -g none --stdio 2>/dev/null > $O/$what.self.txt
  perf report -i /tmp/p.$what --children --percent-limit 0.8 -g none --stdio 2>/dev/null > $O/$what.children.txt
done
ls -la $O
