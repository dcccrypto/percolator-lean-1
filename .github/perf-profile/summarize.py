#!/usr/bin/env python3
import glob
import os
import sys

prof_dir = sys.argv[1]
prefix = sys.argv[2] if len(sys.argv) > 2 else ""
out_all = sys.argv[3] if len(sys.argv) > 3 else None
out_top_srcs = sys.argv[4] if len(sys.argv) > 4 else None

rows = []
for p in sorted(glob.glob(os.path.join(prof_dir, "*.tsv"))):
    with open(p) as f:
        line = f.read().strip()
    if not line:
        continue
    parts = line.split("\t")
    if len(parts) < 8:
        continue
    mod, wall, user, syss, rss_kb, rc, olean_b, src = parts[:8]
    if prefix and not mod.startswith(prefix):
        continue
    try:
        rows.append({
            "mod": mod,
            "wall": float(wall),
            "user": float(user),
            "sys": float(syss),
            "rss_kb": int(rss_kb),
            "rss_gib": int(rss_kb) / (1024 * 1024),
            "rc": int(rc),
            "olean_b": int(olean_b),
            "olean_mb": int(olean_b) / (1024 * 1024),
            "src": src,
        })
    except ValueError:
        pass

if out_all:
    with open(out_all, "w") as f:
        f.write("module\twall_s\tuser_s\tsys_s\tmaxrss_kb\trss_gib\tolean_bytes\trc\tsrc\n")
        for r in sorted(rows, key=lambda x: -x["user"]):
            f.write(f"{r['mod']}\t{r['wall']:.2f}\t{r['user']:.2f}\t{r['sys']:.2f}\t{r['rss_kb']}\t{r['rss_gib']:.3f}\t{r['olean_b']}\t{r['rc']}\t{r['src']}\n")

print(f"Total modules ({prefix or 'ALL'}): {len(rows)}")
print(f"Sum user_s: {sum(r['user'] for r in rows):.1f}s  Sum sys_s: {sum(r['sys'] for r in rows):.1f}s  Sum olean: {sum(r['olean_mb'] for r in rows):.1f} MiB")

def show(title, key, n=25):
    print(f"\n=== TOP {n} BY {title} ({prefix or 'ALL'}) ===")
    print(f"{'#':>2}  {'user_s':>7}  {'wall_s':>7}  {'rss_GiB':>7}  {'olean_MB':>8}  module")
    for i, r in enumerate(sorted(rows, key=lambda x: -x[key])[:n], 1):
        print(f"{i:2d}  {r['user']:7.2f}  {r['wall']:7.2f}  {r['rss_gib']:7.3f}  {r['olean_mb']:8.2f}  {r['mod']}")

show("USER_S", "user", 25)
show("PEAK_RSS", "rss_kb", 25)
show("OLEAN_SIZE", "olean_b", 20)

if out_top_srcs:
    seen = set()
    picked = []
    for key, n in [("user", 20), ("rss_kb", 20), ("olean_b", 5)]:
        for r in sorted(rows, key=lambda x: -x[key])[:n]:
            if r["src"] and r["mod"] not in seen:
                seen.add(r["mod"])
                picked.append((r["mod"], r["src"]))
    with open(out_top_srcs, "w") as f:
        for mod, src in picked:
            f.write(f"{mod}\t{src}\n")
    print(f"\nWrote {len(picked)} unique top modules to {out_top_srcs}")
