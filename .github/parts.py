#!/usr/bin/env python3
"""plan DIR | run DIR OUT PART | need DIR
Compiles the modules of one certificate in parts, one module at a time, each after those that it imports."""
import os, subprocess, sys, time
cmd, d = sys.argv[1:3]
SHARDS = 14
LIMIT = 9000
rows = [l.rstrip("\n").split("\t") for l in open(f"{d}/modules.tsv")]
needs = {r[0]: r[1].split() if len(r) > 1 else [] for r in rows}
order = [r[0] for r in rows]
final = order[-1]
short = lambda n: n[len(final):].lstrip("_") or "final"
size = {n: os.path.getsize(f"{d}/{n}.lean") for n in order}
part = {}
for n in order:
    s = short(n)
    if s.startswith("data_") or s in ("base", "defs"): part[n] = "base"
    elif s.startswith("source"): part[n] = "source"
    elif s == "final": part[n] = "final"
    elif any(short(m).startswith("source") for m in needs[n]): part[n] = "source"
rest = sorted((n for n in order if n not in part), key=lambda n: -size[n])
load = [0] * SHARDS
for kind in ("steps", "lowered", "chunks", "side"):
    for i, n in enumerate(x for x in rest if short(x).startswith(kind)):
        k = min(range(SHARDS), key=lambda j: (load[j], j))
        # a chunk or side module holds little text and dear proofs
        load[k] += size[n] + (3000000 if kind in ("chunks", "side") else 200000)
        part[n] = str(k)
if cmd == "plan":
    for p in ["base", "source", "final"] + [str(i) for i in range(SHARDS)]:
        ns = [n for n in order if part[n] == p]
        print(p, sum(size[n] for n in ns), " ".join(short(n) for n in ns))
    sys.exit()
out, want = sys.argv[3], sys.argv[4]
env = dict(os.environ, LEAN_PATH=d)
bad = []
tsv = open(f"{out}/times-{want}.tsv", "a")
# the small ones first, so that a part that breaks off leaves as much as possible done
todo = [n for n in order if part[n] == want]
if want not in ("base", "source"): todo.sort(key=lambda n: size[n])
for n in todo:
    o = f"{d}/{n}.olean"
    if os.path.exists(o): print("have", short(n)); continue
    if any(part[m] == want and not os.path.exists(f"{d}/{m}.olean") for m in needs[n]): print("skipped", short(n)); bad.append(n); continue
    t = time.time()
    r = subprocess.run(["/usr/bin/time", "-f", "%e %U %S %M", "-o", "/tmp/t", "timeout", "-k", "10", str(LIMIT), "lake", "env", "lean", "-R", d,
                        "-o", o + ".new", f"{d}/{n}.lean"], env=env, capture_output=True, text=True)
    log = r.stdout + r.stderr
    open(f"{out}/{short(n)}.log", "w").write(log)
    w, u, s, m = open("/tmp/t").read().split("\n")[-2].split()
    if r.returncode == 0: os.rename(o + ".new", o)
    elif os.path.exists(o + ".new"): os.remove(o + ".new")
    line = f"{short(n)}\t{w}\t{float(u)+float(s):.0f}\t{int(m)/1048576:.1f}\t{size[n]}\t{os.path.getsize(o) if os.path.exists(o) else 0}\t{r.returncode}"
    print(line, flush=True); print(line, file=tsv, flush=True)
    if r.returncode: print(log[:2500], flush=True); bad.append(n)
print("not compiled:", [short(n) for n in bad])
sys.exit(1 if bad else 0)
