#!/usr/bin/env python3
"""plan DIR | run DIR OUT PART [LIMIT]
Compiles the modules of one certificate in parts, each module after those that it imports.
A module that needs more than LIMIT seconds is stopped and named at the end."""
import concurrent.futures as cf, os, re, subprocess, sys, threading, time
cmd, d = sys.argv[1:3]
WORKERS = {"base": 1, "readback": 2, "proofs": 2, "steps": 1}
rows = [l.rstrip("\n").split("\t") for l in open(f"{d}/modules.tsv")]
needs = {r[0]: r[1].split() if len(r) > 1 else [] for r in rows}
order = [r[0] for r in rows]
final = order[-1]
short = lambda n: n[len(final):].lstrip("_") or "final"
size = {n: os.path.getsize(f"{d}/{n}.lean") for n in order}
def part(n):
    s = short(n)
    if s.startswith("data_") or s in ("base", "defs"): return "base"
    if s.startswith(("source", "lowered")): return "readback"
    if s.startswith("steps"): return "steps"
    return "final" if s == "final" else "proofs"
if cmd == "plan":
    for p in ("base", "readback", "proofs", "steps", "final"):
        ns = [n for n in order if part(n) == p]
        print(p, len(ns), sum(size[n] for n in ns), " ".join(f"{short(n)}:{size[n]//1000}k" for n in ns))
    sys.exit()
out, want = sys.argv[3], sys.argv[4]
limit = sys.argv[5] if len(sys.argv) > 5 else "20000"
env = dict(os.environ, LEAN_PATH=d)
todo = [n for n in order if part(n) == want]
big = re.compile(r"theorem machHelperFast_(22|37|53)[A-Z]")
if want != "base": todo.sort(key=lambda n: (want == "proofs" and not big.search(open(f"{d}/{n}.lean").read()), size[n]))
have = lambda n: os.path.exists(f"{d}/{n}.olean")
left = [n for n in todo if not have(n)]
print("have", len(todo) - len(left), "to do", len(left), flush=True)
bad, lock, running = [], threading.Lock(), set()
tsv = open(f"{out}/times-{want}.tsv", "a")
def dearest(n, log):
    """Seconds by theorem, from the profiler's lines, which name a position in the file."""
    starts = [(i, m[1]) for i, l in enumerate(open(f"{d}/{n}.lean"), 1) if (m := re.match(r"(?:theorem|def|instance|noncomputable def|private theorem) (\S+)", l))]
    sums, at = {}, 0
    for l in log.splitlines():
        if m := re.match(r"\S+\.lean:(\d+):\d+", l): at = int(m[1])
        if m := re.search(r"(type checking|elaboration|tactic execution|compilation\S*|\S+) took ([\d.]+)(ms|s)\b", l):
            name = next((x for i, x in reversed(starts) if i <= at), "?")
            k = (name, m[1]); sums[k] = sums.get(k, 0) + float(m[2]) / (1000 if m[3] == "ms" else 1)
    return sorted(((v, *k) for k, v in sums.items()), reverse=True)
def compile(n):
    o = f"{d}/{n}.olean"; t = f"{out}/{short(n)}.time"
    r = subprocess.run(["/usr/bin/time", "-f", "%e %U %S %M", "-o", t, "timeout", "-k", "10", limit, "lake", "env", "lean", "-Dprofiler=true", "-Dprofiler.threshold=2000", "-R", d,
                        "-o", o + ".new", f"{d}/{n}.lean"], env=env, capture_output=True, text=True)
    log = r.stdout + r.stderr
    dear = dearest(n, log)
    with open(f"{out}/{short(n)}.dear", "w") as h: h.write("".join(f"{v:.1f}\t{x}\t{k}\n" for v, x, k in dear))
    open(f"{out}/{short(n)}.log", "w").write(log)
    w, u, s, m = open(t).read().split("\n")[-2].split(); os.remove(t)
    if r.returncode == 0: os.rename(o + ".new", o)
    elif os.path.exists(o + ".new"): os.remove(o + ".new")
    line = f"{short(n)}\t{w}\t{float(u)+float(s):.0f}\t{int(m)/1048576:.1f}\t{size[n]}\t{os.path.getsize(o) if have(n) else 0}\t{r.returncode}"
    with lock:
        print(time.strftime("%H:%M"), line, flush=True); print(line, file=tsv, flush=True)
        print("        " + ", ".join(f"{x} {v:.0f}s" for v, x, k in dear[:6]), flush=True)
        if r.returncode: print(re.sub(r"LsvmKernelCert_\w{16}", "C", "\n".join(l for l in log.splitlines() if " took " not in l))[:1500], flush=True); bad.append(n)
def worker():
    while True:
        with lock:
            ready = [n for n in left if all(have(m) for m in needs[n])]
            if not ready and not running: return
            n = ready[0] if ready else None
            if n: left.remove(n); running.add(n)
        if n is None: time.sleep(5); continue
        try: compile(n)
        finally:
            with lock: running.discard(n)
with cf.ThreadPoolExecutor(WORKERS[want]) as ex: [f.result() for f in [ex.submit(worker) for _ in range(WORKERS[want])]]
print("failed or over the limit:", [short(n) for n in bad], "waiting for those:", [short(n) for n in left])
sys.exit(1 if bad or left else 0)
