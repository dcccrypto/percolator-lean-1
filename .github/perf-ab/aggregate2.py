#!/usr/bin/env python3
"""Aggregate perf-ab2 results: python3 -I aggregate2.py RES_DIR  (RES_DIR/*/*/times.tsv)."""
import csv, glob, os, statistics as st, sys, json
root = sys.argv[1]
rows = []
for f in sorted(glob.glob(os.path.join(root, "*", "*", "times.tsv"))):
    rows += list(csv.DictReader(open(f), delimiter="\t"))
by = {}  # (rep, phase, side) -> (wall, cpu, rssMB, rc)
for r in rows:
    by[(int(r["rep"]), r["phase"], r["side"])] = (float(r["wall_s"]), float(r["user_s"]) + float(r["sys_s"]), float(r["maxrss_kb"]) / 1024, int(r["rc"]))
reps = sorted({k[0] for k in by})
out = []
def med(x): return st.median(x) if x else float("nan")
out.append("### Cold `lake build` (one build per runner; odd reps cold=base, even reps cold=patched)")
out.append("| side | n | wall s median (min-max) | cpu s median | max RSS MB median |")
out.append("|---|---|---|---|---|")
cold = {}
for side in ("base", "patched"):
    v = [by[(r, "cold_build", side)] for r in reps if (r, "cold_build", side) in by and by[(r, "cold_build", side)][3] == 0]
    cold[side] = v
    if v:
        w = [x[0] for x in v]
        out.append(f"| {side} | {len(v)} | {med(w):.0f} ({min(w):.0f}-{max(w):.0f}) | {med([x[1] for x in v]):.0f} | {med([x[2] for x in v]):.0f} |")
if cold["base"] and cold["patched"]:
    out.append(f"\nCold wall change patched vs base (medians): {100*(med([x[0] for x in cold['patched']])/med([x[0] for x in cold['base']])-1):+.1f}%; "
               f"cpu {100*(med([x[1] for x in cold['patched']])/med([x[1] for x in cold['base']])-1):+.1f}%")
phases = sorted({k[1] for k in by if k[1].startswith("inc_") and k[1] not in ("inc_rest", "inc_check")})
out.append("\n### Same-runner rebuild of the changed modules (in-place swap; each side measured in the same job)")
out.append("| module | base wall s (n) | patched wall s (n) | change | base max RSS MB | patched max RSS MB |")
out.append("|---|---|---|---|---|---|")
tb = tp = 0
for ph in phases + ["inc_rest"]:
    b = [by[(r, ph, "base")] for r in reps if (r, ph, "base") in by and by[(r, ph, "base")][3] == 0]
    p = [by[(r, ph, "patched")] for r in reps if (r, ph, "patched") in by and by[(r, ph, "patched")][3] == 0]
    if not b or not p: continue
    mb, mp = med([x[0] for x in b]), med([x[0] for x in p]); tb += mb; tp += mp
    out.append(f"| {ph[4:]} | {mb:.1f} ({len(b)}) | {mp:.1f} ({len(p)}) | {100*(mp/mb-1):+.0f}% | {med([x[2] for x in b]):.0f} | {med([x[2] for x in p]):.0f} |")
if tb:
    out.append(f"| **sum** | {tb:.1f} | {tp:.1f} | {100*(tp/tb-1):+.0f}% | | |")
out.append("\n### Other phases (median wall s, rc=0 only)")
for ph in ("core_check", "dispatch_stmts"):
    for side in ("base", "patched"):
        v = [by[(r, ph, side)][0] for r in reps if (r, ph, side) in by and by[(r, ph, side)][3] == 0]
        if v: out.append(f"- {ph} {side}: {med(v):.1f} (n={len(v)})")
txt = "\n".join(out)
print(txt)
open(os.path.join(root, "summary.md"), "w").write(txt + "\n")
