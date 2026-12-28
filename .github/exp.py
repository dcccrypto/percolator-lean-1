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
C = "_root_.LeanSVM.Compiler."
ex = cf.ThreadPoolExecutor(3)
def one(n, diag=False, limit=900):
    r, w, m = run(("diag_" if diag else "one_") + n, ("set_option diagnostics true\nset_option diagnostics.threshold 500\n" if diag else "") + thms[n], limit=limit)
    k = r.stdout.find("[kernel]")
    return f"{'diag' if diag else 'one'} {n} wall {w:.0f} s, {m:.1f} GB, exit {r.returncode}" + ("\n" + (r.stdout[k:k + 2600] if k >= 0 else r.stdout[:600]) if diag else "")
def look():
    t = f"""theorem sizes : (rawProg.helpers.toList.map (·.blocks.size)) = [] := by decide +kernel
#eval (helperCertSpecs.map fun s => (s.func.blocks.size, s.locs.length, s.inCert.length, (s.outCert.map (·.2.length)).sum, s.func.blocks.toList.map (·.stmts.size) |>.sum))
"""
    r, w, m = run("look", t); return "look\n" + r.stdout[:9000]
print(look(), flush=True)
pieces = {}
for n in thms:
    if m := re.match(r"machHelperFast_(\d+)Piece_", n): pieces[int(m[1])] = pieces.get(int(m[1]), 0) + 1
print("pieces", dict(sorted(pieces.items())), flush=True)
def pick(c): return next((h for h, v in sorted(pieces.items()) if v == c), None)
hs = [h for h in map(pick, (1, 2, 3, 5, 8, 12)) if h is not None]
print("helpers", hs, flush=True)
fs = [ex.submit(one, f"machHelperFast_{h}{k}") for h in hs for k in ("Shape", "Refine", "Code", "Piece_0")]
fs += [ex.submit(one, f"machHelperFast_{h}{k}", True, 1200) for h in hs[1:3] for k in ("Shape", "Refine", "Code", "Piece_0")]
for f in fs: print(f.result(), flush=True)
