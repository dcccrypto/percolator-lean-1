#!/usr/bin/env bash
# prof.sh ARM: where the time of Core's `build --certify` goes: two plain runs, then one with samples
set -uo pipefail
. kit/arms.sh
O=$PWD/out; mkdir -p $O
lscpu | grep 'Model name' | tee $O/cpu.txt
sudo apt-get update -q >/dev/null 2>&1; sudo apt-get install -y linux-tools-common linux-tools-$(uname -r) >/dev/null 2>&1
sudo sysctl -w kernel.perf_event_paranoid=-1 kernel.kptr_restrict=0
cd $1
for r in 1 2; do
  /usr/bin/time -o /tmp/t -f '%e %U %S %M' lake env $BIN build $CORE -o $O/c$r.so --certify > $O/plain$r.log 2>&1; echo "plain $r $(cat /tmp/t)" | tee -a $O/times.txt
done
/usr/bin/time -o /tmp/t -f '%e %U %S %M' lake env $BIN build $CORE -o $O/n.so > $O/nocert.log 2>&1; echo "nocert $(cat /tmp/t)" | tee -a $O/times.txt
lake env perf record -F 199 -g --call-graph fp -o /tmp/p $BIN build $CORE -o /tmp/p.so --certify > $O/perf.log 2>&1
perf report -i /tmp/p --no-children --percent-limit 0.3 -g none --stdio 2>/dev/null > $O/self.txt
perf report -i /tmp/p --children --percent-limit 0.5 -g none --stdio 2>/dev/null > $O/children.txt
perf script -i /tmp/p -F comm,tid,time,ip,sym 2>/dev/null | zstd -T0 -6 -o $O/script.zst -q
sha256sum $O/*.so | tee -a $O/times.txt; rm $O/*.so; ls -la $O
