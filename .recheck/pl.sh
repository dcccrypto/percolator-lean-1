#!/bin/bash
# pl.sh: percolator-lean branches on his newest main, one after the other in one tree. plshas.txt: NAME SHA
R=${R:-$PWD/../.recheck}
mkdir -p "$R/out"
while read -r name sha; do
  git checkout -q -f "$sha" && git clean -qfd -e .lake -e build
  rm -rf build
  CERTIFY_JOBS=1 ./scripts/build-and-test.sh > all.log 2>&1; a=$?
  s=-
  if [ $a != 0 ] && grep -q '^=== 2b' all.log && ! grep -q '^=== 3' all.log; then
    python3 -I - <<'PY'
import json, hashlib
t = open('programs.json').read()
for p in json.loads(t):
    b = open('build/' + p['file'], 'rb').read()
    h = hashlib.sha256(b).hexdigest()
    if h != p['sha256']:
        print('changed', p['file'], p['size'], '->', len(b), h)
        t = t.replace('"size": %d,\n   "sha256": "%s"' % (p['size'], p['sha256']), '"size": %d,\n   "sha256": "%s"' % (len(b), h))
open('programs.json', 'w').write(t)
PY
    cp programs.json "$R/out/programs-$name.json"
    python3 -B scripts/check_certified_artifacts.py --check-build-dir build && cargo test --manifest-path svm-runner/Cargo.toml --release > s.log 2>&1; s=$?
    grep -E "^test result|FAILED|panicked|^error" s.log | cut -c1-200 | head -30
  fi
  grep -E "^===|^error|^✖|panicked|^test result|FAILED" all.log | cut -c1-300 | tail -30
  echo "RESULT $name ${sha:0:8} build-and-test=$a stories-after-new-hashes=$s"
done < "$R/plshas.txt"
