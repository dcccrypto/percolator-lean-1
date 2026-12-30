#!/usr/bin/env bash
# Compare all (entry, sha, kind, name, normalized type Expr) across every passing certificate
# between tree `a` (before) and tree `b` (after). Run from the parent dir containing `a`, `b`, `ci`, `out`.
set -euo pipefail

for t in a b; do
  python3 -I - "$t/.lake/build/cert-cache" "out/$t.manifest" <<'PY'
import os, re, sys
root, out = sys.argv[1], sys.argv[2]
rows = []
for sha in sorted(os.listdir(root)):
    sp = os.path.join(root, sha)
    if not os.path.isdir(sp): continue
    for run in sorted(os.listdir(sp)):
        rp = os.path.join(sp, run)
        if not os.path.isdir(rp): continue
        oleans = sorted(f[:-6] for f in os.listdir(rp) if f.endswith('.olean'))
        finals = [m for m in oleans if re.fullmatch(r'LsvmKernelCert_[0-9a-f]+', m)]
        if not finals: continue
        assert len(finals) == 1, (rp, finals)
        entry = re.sub(r'_[0-9]+$', '', run)
        rows.append(f"{os.path.abspath(rp)}\t{finals[0]}\t{entry}\t{sha}\t{','.join(oleans)}\n")
open(out, 'w').writelines(rows)
print(f"{out}: {len(rows)} passing certs")
PY
  (cd "$t" && lake env lean --run ../ci/perf/dump_stmts.lean "../out/$t.manifest" "../out/$t") | tee "out/$t.dump.summary"
done

for ext in thms all; do
  LC_ALL=C sort "out/a.$ext" > "out/a.$ext.sorted"
  LC_ALL=C sort "out/b.$ext" > "out/b.$ext.sorted"
  na=$(wc -l < "out/a.$ext.sorted")
  nb=$(wc -l < "out/b.$ext.sorted")
  ob=$(LC_ALL=C comm -23 "out/a.$ext.sorted" "out/b.$ext.sorted" | wc -l)
  oa=$(LC_ALL=C comm -13 "out/a.$ext.sorted" "out/b.$ext.sorted" | wc -l)
  echo "LIST $ext: before=$na after=$nb only-before=$ob only-after=$oa" | tee -a out/lists.summary
  if [ "$ob" != 0 ] || [ "$oa" != 0 ]; then
    echo "--- sample only-before ($ext) ---"
    LC_ALL=C comm -23 "out/a.$ext.sorted" "out/b.$ext.sorted" | head -10 | cut -c1-200
    echo "--- sample only-after ($ext) ---"
    LC_ALL=C comm -13 "out/a.$ext.sorted" "out/b.$ext.sorted" | head -10 | cut -c1-200
    exit 1
  fi
done
# Remove huge raw dump files before artifact upload; keep summaries and checksums.
sha256sum out/a.thms.sorted out/b.thms.sorted out/a.all.sorted out/b.all.sorted | tee -a out/lists.summary
rm -f out/a.thms out/b.thms out/a.all out/b.all out/a.thms.sorted out/b.thms.sorted out/a.all.sorted out/b.all.sorted
echo "ALL (name, statement) LISTS EXACTLY EQUAL"
