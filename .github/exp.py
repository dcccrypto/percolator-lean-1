#!/usr/bin/env python3
"""exp.py DIR OUT: times of sample theorems of a certificate whose base is compiled."""
import concurrent.futures as cf, glob, os, re, subprocess, sys
d, out = sys.argv[1:3]
os.makedirs(out, exist_ok=True)
final = open(f"{d}/modules.tsv").read().rstrip("\n").split("\n")[-1].split("\t")[0]
env = dict(os.environ, LEAN_PATH=d)
def blocks(f): return re.split(r"\n(?=theorem |def |end )", open(f).read())
heads, thms = {}, {}
for f in sorted(glob.glob(f"{d}/{final}_chunks*.lean")):
    bs = blocks(f); head = bs[0]; foot = "\n".join(b for b in bs if b.startswith("end "))
    for b in bs[1:]:
        if m := re.match(r"theorem (\S+)", b): thms[m[1]] = b
print(len(thms), "theorems")
fam = {}
for n in thms: fam.setdefault(re.sub(r"\d+", "#", n), []).append(n)
print({k: len(v) for k, v in fam.items()})
head = head.rstrip("\n")
def run(tag, body, opts=(), limit=900):
    p = f"{d}/exp_{tag}.lean"; open(p, "w").write(head + "\n" + body + "\n" + foot + "\n")
    r = subprocess.run(["/usr/bin/time", "-f", "TIME %e %U %M", "timeout", str(limit), "lake", "env", "lean", "-DElab.async=false", *opts, p], env=env, capture_output=True, text=True)
    open(f"{out}/{tag}.log", "w").write(r.stdout + r.stderr)
    t = re.search(r"TIME (\S+) (\S+) (\d+)", r.stderr); return r, float(t[1]), int(t[3]) / 1048576
def each(tag, names):
    """Seconds of each theorem's kernel check."""
    r, w, m = run(tag, "\n".join(thms[n] for n in names), ("-Dprofiler=true", "-Dprofiler.threshold=20"))
    starts, line = [], len((head + "\n").split("\n"))
    for n in names: starts.append((line, n)); line += len(thms[n].split("\n"))
    sums, at = {n: 0 for n in names}, 0
    for l in r.stdout.splitlines():
        if x := re.match(r"\S+\.lean:(\d+):", l): at = int(x[1])
        if x := re.search(r" took ([\d.]+)(ms|s)\b", l):
            n = next((n for a, n in reversed(starts) if a <= at), names[0]); sums[n] += float(x[1]) / (1000 if x[2] == "ms" else 1)
    return sums, w, m, r.returncode
jobs = []
ex = cf.ThreadPoolExecutor(3)
# 1. the families, twelve of each from end to end
def family(k):
    v = fam[k]; pick = [v[i * (len(v) - 1) // 11] for i in range(12)] if len(v) > 12 else v
    s, w, m, c = each("fam_" + re.sub(r"\W", "", k), pick)
    return f"family {k} ({len(v)}): sample sum {sum(s.values()):.1f} s, wall {w:.0f}, {m:.1f} GB, exit {c}: " + ", ".join(f"{n} {t:.2f}" for n, t in s.items())
fs = [ex.submit(family, k) for k in sorted(fam, key=lambda k: -len(fam[k]))]
# 2. blocks of 64 nodes: eight theorems against one
whole = {}
for n, t in thms.items():
    if m := re.match(r"theorem chunkIn_(\d+) : \(\(block_(\d+)\.drop (\d+)\)\.take 8\)\.all (nodePredIn_\d+)", t): whole.setdefault((int(m[2]), m[4]), []).append(n)
full = sorted(k for k, v in whole.items() if len(v) == 8)
print("blocks with eight chunks of one function:", len(full), "of", len({k[0] for k in whole}))
def block(k):
    b, p = k
    s, w1, m1, c1 = each(f"b{b}_eight", whole[k])
    r, w2, m2 = run(f"b{b}_one", f"theorem one : block_{b}.all {p} = true := by decide +kernel", ("-Dprofiler=true", "-Dprofiler.threshold=20"))
    tk = [l for l in r.stdout.splitlines() if "type checking took" in l]
    return f"block {b} {p}: eight {sum(s.values()):.1f} s (wall {w1:.0f}, {m1:.1f} GB, exit {c1}), one: {tk} (wall {w2:.0f}, {m2:.1f} GB, exit {r.returncode})"
bs = [ex.submit(block, full[i * (len(full) - 1) // 9]) for i in range(10)]
for f in fs + bs: print(f.result(), flush=True)
# 3. what the kernel unfolds, and the two lookups alone
C = "_root_.LeanSVM.Compiler."
def diag(n):
    r, w, m = run("diag_" + n, "set_option diagnostics true\nset_option diagnostics.threshold 300\n" + thms[n], limit=1200)
    k = r.stdout.find("[kernel]"); return f"diag {n} wall {w:.0f}\n{r.stdout[k:k + 3000] if k >= 0 else r.stdout[:600]}"
ci = fam.get("chunkIn_#", [])
ds = [ex.submit(diag, ci[len(ci) * q // 100]) for q in (15, 50, 85)]
def look():
    t = f"""theorem count : rawProg.helpers.size = 0 := by decide +kernel
theorem lastHelper : ({C}findHelper? rawProg.helpers.toList (rawProg.helpers.back!.labelPrefix)).isSome = true := by decide +kernel
theorem firstHelper : ({C}findHelper? rawProg.helpers.toList (rawProg.helpers[0]!.labelPrefix)).isSome = true := by decide +kernel
theorem blockCounts : (rawProg.helpers.toList.map (·.blocks.size)) = [] := by decide +kernel
"""
    r, w, m = run("look", t, ("-Dprofiler=true", "-Dprofiler.threshold=1")); return "look\n" + r.stdout[:5000]
ds.append(ex.submit(look))
for f in ds: print(f.result(), flush=True)
