#!/usr/bin/env bash
# bench-certify.sh MODE ROUNDS NAME=SHA...   times the Core's certification with several lean-svm commits, in turns
set -euo pipefail
mode=$1; rounds=$2; shift 2
out=$PWD/out; mkdir -p "$out"; names=()
{ grep -m1 'model name' /proc/cpuinfo; nproc; free -g | sed -n 2p; } | tee "$out/runner.txt"
for v in "$@"; do
  n=${v%%=*}; sha=${v#*=}; names+=("$n")
  git worktree add -q --detach "$PWD/w-$n" "$PERC_SHA"
  ( cd "w-$n"
    sed -i 's/^import LeanSVM.Verify.TypedProgram$/import LeanSVM.Verify.TypedProgramCore\nimport LeanSVM.Verify.TypedCpi/' Percolator/Layout.lean
    python3 - "$sha" "$SVM_URL" <<'PY'
import json,re,sys
sha,url=sys.argv[1:3]
d=json.load(open("lake-manifest.json"))
for p in d["packages"]:
    if p["name"].strip("«»")=="lean-svm": p["rev"]=p["inputRev"]=sha; p["url"]=url
json.dump(d,open("lake-manifest.json","w"),indent=1)
t=open("lakefile.toml").read()
t,n=re.subn(r'(name = "lean-svm"\n)git = "[^"]+"\nrev = "[^"]+"',rf'\1git = "{url}"\nrev = "{sha}"',t,count=1); assert n==1
open("lakefile.toml","w").write(t)
PY
    lake build Percolator.Core.Program lean-svm:lean-svm > "$out/build-$n.log" 2>&1 || { tail -40 "$out/build-$n.log"; exit 1; }
    got=$(git -C .lake/packages/lean-svm rev-parse HEAD); echo "$n $got"; [ "$got" = "$sha" ]
    git -C .lake/packages/lean-svm log -1 --format='%h %ci %s' )
done
echo "round variant wall user sys maxrss_kb sha256" | tee "$out/$mode.tsv"
one() { local r=$1 n=$2
  ( cd "w-$n"; svm=.lake/packages/lean-svm/.lake/build; export LEAN_PATH="$PWD/$svm/lib/lean:$PWD/.lake/build/lib/lean"; mkdir -p t
    if [ "$mode" = build ]; then args=(build Percolator.Core.Program Percolator.Core.program -o t/core.so --certify); else args=(certify Percolator.Core.Program Percolator.Core.program); fi
    rc=0; /usr/bin/time -f '%e %U %S %M' -o t/time "$svm/bin/lean-svm" "${args[@]}" > "$out/$mode-$n-$r.log" 2>&1 || rc=$?
    h=$([ "$mode" = build ] && sha256sum t/core.so | cut -c1-16 || sha256sum "$out/$mode-$n-$r.log" | cut -c1-16)
    echo "$r $n $(tail -1 t/time) $h rc=$rc" | tee -a "$out/$mode.tsv" ); }
for r in $(seq 1 "$rounds"); do
  if [ $((r % 2)) = 1 ]; then order=("${names[@]}"); else order=(); for n in "${names[@]}"; do order=("$n" "${order[@]}"); done; fi
  for n in "${order[@]}"; do one "$r" "$n"; done
done
