#!/usr/bin/env bash
# One leg of the measurement. Results: out/summary.txt
set -uo pipefail
W=$GITHUB_WORKSPACE; K=$W/kit; O=$W/out; mkdir -p "$O"; S=$O/summary.txt; : > "$S"
say() { echo "$*" | tee -a "$S"; }
what=${1%-*}; side=${1#*-}; REV=$NEW; [ "$side" = old ] && REV=$OLD; [ "$side" = mid ] && REV=$MID
say "leg $1 rev $REV $(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2)"
# t NAME LIMIT cmd...: one line with exit, seconds, CPU seconds and the largest process
t() {
  local n=$1 lim=$2; shift 2; local rc=0
  /usr/bin/time -o "$O/$n.time" -f '%e %U %S %M' timeout -k 10 "$lim" "$@" > "$O/$n.log" 2>&1 || rc=$?
  read -r w u s m < <(tail -n1 "$O/$n.time")
  say "$n exit=$rc wall=$w cpu=$(awk "BEGIN{print $u+$s}") rssMB=$((m/1024)) | $(grep -E 'kernel-proof (PASS|FAIL)|certify error|rror:|refused' "$O/$n.log" | head -1 | cut -c1-220)"
  return $rc
}
tree() { git init -q "$1" && git -C "$1" fetch -q --depth "$4" "https://github.com/$2" "$3" && git -C "$1" checkout -q FETCH_HEAD; }

case $what in small|pairs|squares|tool|kernel|shapes) lib=1;; *) lib=;; esac
part() { [ "$what" = small ] || [ "$what" = "$1" ]; }
if [ -n "$lib" ]; then
  tree "$W/src" aeyakovenko/lean-svm "$REV" 200; cd "$W/src"
  [ "$side" = fix ] && { git apply "$K/number.diff" || exit 1; }
  t build 7200 lake build lean-svm || { tail -30 "$O/build.log"; exit 1; }
fi

[ "$what" = tool ] && { command -v gdb || { sudo apt-get update -q && sudo apt-get install -y -q gdb; }; } > "$O/gdb.log" 2>&1 || true
if [ "$what" = kernel ]; then
  say "$(PARALLEL=2 MIN_GB=6 timeout 18000 bash scripts/check-certify-kernel.sh 2>&1 | tee "$O/kernel.log" | grep -E 'FAIL|OK|certified|ChainRefines')"
  exit 0
fi

if [ -n "$lib" ]; then
  B=.lake/build/bin/lean-svm; L=.lake/build/lib/lean
  lake build LeanSVM.Compiler.MeaningSame LeanSVM.Compiler.CertifyDriver LeanSVM.Verify.MeaningHelperTest LeanSVM.Verify.MeaningJoinTest LeanSVM.Verify.MeaningLoopTest Examples.Counter 2>&1 | tail -2
  for m in Pairs Squares Chains; do t "mod-$m" 1800 lake env lean -R "$K" -o "$L/$m.olean" "$K/$m.lean" || cat "$O/mod-$m.log" | head -40; done
  if part pairs; then for p in cmp call twice loop near kept sum; do
    t "$p-src" 1200 lake env $B certify Pairs "LeanSVM.Lane.${p}Src" --kernel-proof --jobs 4
    [ "$side" = old ] || t "$p-swap" 1200 lake env $B certify Pairs "LeanSVM.Lane.${p}Swap" --kernel-proof --jobs 4
  done; fi
  if [ "$side" = new ] && part pairs; then
    for p in cmp loop; do
      lake env $B build Pairs "LeanSVM.Lane.${p}Other" -o "$O/$p.so" --certify > /dev/null 2>&1
      t "$p-file" 1200 lake env $B certify Pairs "LeanSVM.Lane.${p}Src" --so "$O/$p.so" --kernel-proof --jobs 4
    done
  fi
  if [ "$side" = fix ]; then for m in MeaningJoinTest MeaningArithTest MeaningHelperTest MeaningLoopTest MeaningMemTest MeaningRefusalTest; do t "test-$m" 3000 lake build "LeanSVM.Verify.$m"; done; fi
  if part shapes; then
    lake build LeanSVM.Verify.MeaningJoinTest 2>&1 | tail -1
    t mod-Shapes 1800 lake env lean -R "$K" -o "$L/Shapes.olean" "$K/Shapes.lean" || head -40 "$O/mod-Shapes.log"
    for k in 1 3 4 5 6; do for s in Nam Ite; do par "$s$k" 300 lake env lean "$K/$s$k.lean"; done; done; wait
    J=LeanSVM.Verify.MeaningJoinTest
    asked() { lake env $B read-back "$1" "$2" "$O/$3.lean" > "$O/$3.rb" 2>&1; timeout 300 lake env lean -Dweak.trace.svm.same.ring=true "$O/$3.lean" > "$O/$3.ring" 2>&1; say "ring $3 exit=$? asked $(grep -c 'asked' "$O/$3.ring") found $(grep -c 'found' "$O/$3.ring")"; }
    for e in capEntry ageEntry noteEntry bandEntry leftEntry choiceEntry quotientEntry; do while [ "$(jobs -rp | wc -l)" -ge 3 ]; do sleep 1; done; asked $J $J.$e $e & done
    for v in 1 2 3 4 5 6 7 8; do for k in 2 5; do while [ "$(jobs -rp | wc -l)" -ge 3 ]; do sleep 1; done; asked Shapes "LeanSVM.Lane.Shapes.v${v}k$k" "v${v}k$k" & done; done; wait
    for v in 1 2 3 4 5 6 7 8; do for k in 2 5 6; do t "v${v}k$k" 300 lake env $B certify Shapes "LeanSVM.Lane.Shapes.v${v}k$k" --kernel-proof --jobs 4; done; done
  fi
  if part squares; then
  for k in 0 1 2 3 4 5 6 7; do t "tac$k" 400 lake env lean "$K/Tac$k.lean" || { [ $? -ge 124 ] && break; }; done
  for k in 0 1 2 3 4 5 6 7 8; do t "square$k" 400 lake env $B certify Squares "LeanSVM.Lane.Squares.s$k" --kernel-proof --jobs 4 || { [ $? -ge 124 ] && break; }; done
  fi
  par() { while [ "$(jobs -rp | wc -l)" -ge 3 ]; do sleep 1; done; t "$@" & }
  if part tool; then for c in 6x4 7x4 8x4 9x4 10x4 9x2 12x2 24x2 9x3 12x3; do par "chain$c" 300 lake env $B build Chains "LeanSVM.Lane.Chain$c.entry" -o "$O/c$c.so" --certify; done; wait; fi
  rm -f "$O"/*.so
  if { [ "$side" = new ] || [ "$side" = mid ]; } && part tool; then
    git show 7280d209:LeanSVM/Compiler/LowerRegFacts.lean 2>/dev/null | sed 's/LowerRegFacts/OldRegFacts/g' > LeanSVM/Compiler/OldRegFacts.lean
    cp "$K/LaneTool.lean" .; printf '\n[[lean_exe]]\nname = "lane-tool"\nroot = "LaneTool"\nsupportInterpreter = true\n' >> lakefile.toml
    t tool 3600 lake build lane-tool || tail -60 "$O/tool.log"
    T=.lake/build/bin/lane-tool
    M=LeanSVM.Verify
    for c in 7x4 8x4 9x4 12x2 24x2; do say "stages $c"; timeout 120 lake env $T stages Chains "LeanSVM.Lane.Chain$c.entry" 2>&1 | tee -a "$S"; done
    lake env $T stages Chains LeanSVM.Lane.Chain12x4.entry > "$O/12x4.log" 2>&1 & sleep 45; id=$(pgrep -f '^.lake/build/bin/lane-tool stages' | head -1)
    for i in 1 2 3; do sudo gdb -p "$id" -batch -ex 'thread apply all bt 60' 2>/dev/null | grep -E '^(#|Thread)' | cut -c1-200 > "$O/stack$i.txt"; grep -oE 'l_[A-Za-z0-9_]*|lp_[A-Za-z0-9_]*' "$O/stack$i.txt" | uniq -c | head -25 | tee -a "$S"; sleep 3; done; sudo kill "$id"; cat "$O/12x4.log" | tee -a "$S"
    for c in 6x4 8x4 12x2; do timeout 300 lake env $T facts Chains "LeanSVM.Lane.Chain$c.entry" 2>&1 | tail -3 | tee -a "$S"; done
    for e in "$M.MeaningHelperTest joinEntry" "$M.MeaningHelperTest boolJoinEntry" "$M.MeaningHelperTest quoteEntry" "$M.MeaningHelperTest viewEntry" "$M.MeaningJoinTest capEntry" "$M.MeaningJoinTest codeJoinEntry" "$M.MeaningLoopTest searchEntry" "$M.MeaningLoopTest pairsEntry"; do
      set -- $e; timeout 600 lake env $T facts "$1" "$1.$2" 2>&1 | tail -3 | tee -a "$S"
      timeout 600 lake env $T mutate "$1" "$1.$2" > "$O/mutate-$2.log" 2>&1; tail -1 "$O/mutate-$2.log" | tee -a "$S"
    done
    for p in call twice loop; do timeout 600 lake env $T mutate Pairs "LeanSVM.Lane.${p}Src" > "$O/mutate-$p.log" 2>&1; tail -1 "$O/mutate-$p.log" | tee -a "$S"; done
  fi
  exit 0
fi

pin() { sed -i -E "s/(rev = \")[0-9a-f]{40}/\1$REV/" lakefile.toml; sed -i -E "/lean-svm.git/,/rev\"/ s/(\"rev\": \")[0-9a-f]{40}/\1$REV/; s/(\"inputRev\": \")[0-9a-f]{40}/\1$REV/" lake-manifest.json; grep -n "$REV" lakefile.toml lake-manifest.json; }

if [ "$what" = nine ] || [ "$what" = proof ] || [ "$what" = stages ] || [ "$what" = reward ]; then
  tree "$W/p" aeyakovenko/percolator-lean 01a93dd3c529a0e342ade84b0f5f1d5e8ed68d4f 1; cd "$W/p"; pin
  grep -E '^build P' scripts/build-and-test.sh > "$O/lines"
  t tool 7200 lake build lean-svm:lean-svm || tail -40 "$O/tool.log"
  t source 14400 lake build $(awk '{print $2}' "$O/lines") || grep -A12 'error' "$O/source.log" | head -80
  B=.lake/packages/lean-svm/.lake/build/bin/lean-svm; mkdir -p build
  if [ "$what" = stages ]; then
    ( cd .lake/packages/lean-svm; git fetch -q --depth 1 https://github.com/aeyakovenko/lean-svm 7280d20918437f930b173dd1587b5ee08767c313; git show FETCH_HEAD:LeanSVM/Compiler/LowerRegFacts.lean | sed 's/LowerRegFacts/OldRegFacts/g' > LeanSVM/Compiler/OldRegFacts.lean
      cp "$K/LaneTool.lean" .; printf '\n[[lean_exe]]\nname = "lane-tool"\nroot = "LaneTool"\nsupportInterpreter = true\n' >> lakefile.toml )
    t lanetool 3600 lake build lean-svm/lane-tool || tail -40 "$O/lanetool.log"
    T=.lake/packages/lean-svm/.lake/build/bin/lane-tool
    while read -r _ mod ent _; do say "stages $ent"; timeout 1500 lake env $T stages "$mod" "$ent" 2>&1 < /dev/null | tee -a "$S"; timeout 1500 lake env $T facts "$mod" "$ent" 2>&1 < /dev/null | tail -2 | tee -a "$S"; done < "$O/lines"
    exit 0
  fi
  if [ "$what" = reward ]; then
    ( while sleep 20; do echo "$(date +%T) $(free -m | awk 'NR==2{print $3} NR==3{print $3}' | tr '\n' ' ')"; done > "$O/memory.txt" ) & w=$!
    t proof-Reward 14400 lake env $B certify Percolator.RewardModule Percolator.Reward.Handlers.dispatch --kernel-proof --jobs 1 < /dev/null; kill $w
    for f in .lake/build/cert-cache/*/*/lean.log; do [ -e "$f" ] && { cp "$f" "$O/"; grep -nE 'error|uncaught|killed|memory|exit' "$f" | head -20 | cut -c1-400 | tee -a "$S"; }; done
    sudo dmesg | grep -iE 'killed process|out of memory' | tail -5 | tee -a "$S"; say "largest use MB: $(sort -k2 -n "$O/memory.txt" | tail -1)"; exit 0
  fi
  [ "$what" = proof ] || while read -r _ mod ent _ so rest; do
    n=$(basename "$so" .so); t "$n" 3600 lake env $B build "$mod" "$ent" -o "$so" $rest < /dev/null
    say "   $n $(grep -q "$(sha256sum "$so" | cut -c1-64)" programs.json && echo hash-listed || echo HASH-OTHER)"
  done < "$O/lines"
  [ "$what" = nine ] || for e in "PropAmm Percolator.PropAmm.entry" "LimitBook Percolator.LimitBook.entry" "GovernanceModule Percolator.GovernanceModule.dispatch" "RewardModule Percolator.Reward.Handlers.dispatch"; do
    set -- $e; t "proof-$1" 4500 lake env $B certify "Percolator.$1" "$2" --kernel-proof --jobs 3 < /dev/null
  done
  exit 0
fi

case $what in addons*) addons=1;; *) addons=;; esac
if [ -n "$addons" ]; then
  tree "$W/a" dcccrypto/percolator-lean rw/launch 1; cd "$W/a"
  [ "$side" = old ] && REV=74adc5bc1ecd9956ddeb81448785620766bfd12a; say "add-ons with lean-svm $REV"
  P=$W/a/src/percolator-lean-a653dcf; tree "$P" dcccrypto/percolator-lean 39e23e76ab5791ab434e624874b5980b65c0cad0 1
  # addonsc: with the files of LeanSVM/ that the add-ons' own pin has and this version does not
  shim() { [ "$what" = addonsc ] || return 0
    lake env true > "$O/fetch.log" 2>&1; ( cd .lake/packages/lean-svm && git fetch -q --depth 1 https://github.com/aeyakovenko/lean-svm 74adc5bc1ecd9956ddeb81448785620766bfd12a
      git ls-tree -r --name-only FETCH_HEAD LeanSVM | while read -r f; do [ -e "$f" ] || { mkdir -p "$(dirname "$f")"; git show "FETCH_HEAD:$f" > "$f"; echo "put back $f"; }; done ) | tee -a "$S"; }
  (cd "$P" && pin && shim; cd "$P" && t tool 7200 lake build lean-svm:lean-svm || tail -40 "$O/tool.log")
  cd companions
  ms="BetaGate OpeningStake Launcher FeedRelay LongTailVault"; [ "$what" = addonsb ] && ms="PushFeed BufferTranche PositionCustody RiskController"
  [ "$what" = addonsc ] && ms="$ms BetaGate OpeningStake Launcher FeedRelay LongTailVault"
  for m in $ms; do
    PIN_DIR=$P t "$m" 5400 ./ci/certify-addon.sh "$m" || grep -A8 'error' "$O/$m.log" | head -40 | tee -a "$S"
    so=$(echo "$m" | sed -E 's/([a-z])([A-Z])/\1_\2/g' | tr A-Z a-z).so
    [ -f "certified/$so" ] && say "   $m $(grep -q "$(sha256sum "certified/$so" | cut -c1-64)" ci/rw-elfs.sha256 && echo hash-listed || echo HASH-OTHER)"
  done
fi
exit 0
