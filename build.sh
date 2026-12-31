#!/usr/bin/env bash
# Nine programs and two fixtures of percolator-lean, certified by each of four lean-svm commits.
set -uo pipefail
ROOT=$PWD
git clone -q https://github.com/aeyakovenko/percolator-lean.git p
git -C p checkout -q c1b057463c99a0c583624079b466bfd9696281b9 || exit 1
git clone -q https://github.com/aeyakovenko/lean-svm.git lean-svm
git -C lean-svm fetch -q https://github.com/dcccrypto/lean-svm.git '+refs/heads/r1231/*:refs/remotes/fork/*' || exit 1
git -C lean-svm checkout -q --detach 8393f43f591e5caf7a0b4e68725d0d231bc7bc44 || exit 1
python3 - <<'PY' || exit 1
p = 'p/lakefile.toml'
s = open(p).read()
old = 'git = "https://github.com/aeyakovenko/lean-svm.git"\nrev = "8393f43f591e5caf7a0b4e68725d0d231bc7bc44"'
assert old in s
open(p, 'w').write(s.replace(old, 'path = "../lean-svm"'))
PY
(cd p && lake update lean-svm) || exit 1
rc=0
for pair in base:8393f43f591e5caf7a0b4e68725d0d231bc7bc44 c272:907a208767e82dce9c1c146a3b7dc971bb400ac9 \
            c282:393fccddbbc59ee7d611e8edd63c4d0cb56ba27d both:1cb42fc54ce6cc494bc98a148f51bc942435dbad; do
  v=${pair%%:*}; sha=${pair#*:}
  echo "=== $v $sha $(date +%T)"
  git -C lean-svm checkout -q --detach "$sha" || { rc=1; continue; }
  cd p
  if ! lake build Percolator.Core.Program Percolator.PropAmm Percolator.OracleAdapter Percolator.RewardModule \
      Percolator.BufferPoolsModule Percolator.TestMatcher Percolator.LimitBook Percolator.EwmaOracle \
      Percolator.GovernanceModule Percolator.IncentivesModule Examples.Noop lean-svm:lean-svm > "$ROOT/out/build-$v.log" 2>&1; then
    echo "$v: lake build FAILED"; grep -E "^error" -A8 "$ROOT/out/build-$v.log" | head -40; rc=1; cd "$ROOT"; continue
  fi
  rm -rf build; mkdir -p build
  grep '^build ' scripts/build-and-test.sh | LEAN_PATH="../lean-svm/.lake/build/lib/lean:.lake/build/lib/lean" \
    xargs -P 2 -L 1 ../lean-svm/.lake/build/bin/lean-svm > "$ROOT/out/certify-$v.log" 2>&1 \
    || { echo "$v: certify FAILED"; tail -30 "$ROOT/out/certify-$v.log"; rc=1; }
  mkdir -p "$ROOT/elfs/$v"; cp build/*.so "$ROOT/elfs/$v/"
  echo "$v: $(ls "$ROOT/elfs/$v" | wc -l) programs"
  (cd build && for f in *.so; do echo "SIZE $v $f $(stat -c %s "$f") $(sha256sum "$f" | cut -c1-16)"; done)
  if [ "$v" = base ]; then
    python3 -B scripts/check_certified_artifacts.py --check-build-dir build > "$ROOT/out/base-hashes.log" 2>&1
    echo "CONTROL base hashes against programs.json: exit $?"; tail -3 "$ROOT/out/base-hashes.log"
  fi
  cd "$ROOT"
done
exit $rc
