#!/usr/bin/env python3
"""Aggregate times.tsv files (res/*/*/times.tsv) per variant: median, min-max, per-pair change.
Only complete pairs count (both sides rc=0 for lake_build); certify/std entries only when rc=0 on both sides."""
import csv, glob, json, os, statistics as st, sys

root = sys.argv[1]
rows = []
for f in sorted(glob.glob(os.path.join(root, "*", "*", "times.tsv"))):
    with open(f) as fh:
        rows += list(csv.DictReader(fh, delimiter="\t"))
data = {}  # variant -> rep -> side -> phase -> (rc, wall, cpu, rss_mb)
for r in rows:
    data.setdefault(r["variant"], {}).setdefault(int(r["rep"]), {"base": {}, "patched": {}})[r["side"]][r["phase"]] = (
        int(r["rc"]), float(r["wall_s"]), float(r["user_s"]) + float(r["sys_s"]), float(r["maxrss_kb"]) / 1024.0)

out, lines = {}, []
for variant, reps in sorted(data.items()):
    for kind in ("lake_build", "core_check", "certify_", "std_"):
        for idx, name in ((1, "wall"), (2, "cpu")):
            b, p, ratios = [], [], []
            for rep, sides in sorted(reps.items()):
                B, P = sides["base"], sides["patched"]
                if kind in ("lake_build", "core_check"):
                    if kind not in B or kind not in P or B[kind][0] or P[kind][0]:
                        continue
                    x, y = B[kind][idx], P[kind][idx]
                else:
                    ok = {k for k in B if k in P and B[k][0] == 0 and P[k][0] == 0}
                    if not ok or "lake_build" not in B or "lake_build" not in P:
                        continue
                    x = sum(B[k][idx] for k in ok if k.startswith(kind)); y = sum(P[k][idx] for k in ok if k.startswith(kind))
                    if x == 0:
                        continue
                b.append(x); p.append(y); ratios.append(y / x - 1)
            if not b:
                continue
            label = {"lake_build": "lake build", "core_check": "Core.Check", "certify_": "certify phase", "std_": "plain ELF builds"}[kind]
            out[f"{variant}/{label}/{name}"] = dict(n=len(b), base=b, patched=p, pair_change_pct=[round(100 * r, 2) for r in ratios])
            lines.append(f"| {variant} | {label} {name} | {len(b)} | {st.median(b):.1f} ({min(b):.1f}-{max(b):.1f}) | "
                         f"{st.median(p):.1f} ({min(p):.1f}-{max(p):.1f}) | "
                         f"{100 * st.median(ratios):+.1f}% ({100*min(ratios):+.1f}..{100*max(ratios):+.1f}%) |")
hdr = ["| variant | metric (s) | complete pairs | base median (min-max) | variant median (min-max) | per-pair change, median (range) |",
       "|---|---|---|---|---|---|"]
txt = "\n".join(hdr + lines)
print(txt)
json.dump(out, open(os.path.join(root, "summary.json"), "w"), indent=1)
open(os.path.join(root, "summary.md"), "w").write(txt + "\n")
