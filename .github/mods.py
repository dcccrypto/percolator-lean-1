#!/usr/bin/env python3
"""names DIR | run DIR OUT GROUP.. | measure DIR OUT GROUP.. | diag DIR OUT GROUP..
Compiles the modules of one certificate, one at a time, as `certify` does, and writes wall, CPU and peak memory of each."""
import json, os, re, subprocess, sys, time
cmd, d = sys.argv[1:3]
rows = [l.rstrip("\n").split("\t") for l in open(f"{d}/modules.tsv")]
mods = [(r[0], r[1].split() if len(r) > 1 else []) for r in rows]
final = mods[-1][0]
short = lambda n: n[len(final):].lstrip("_") or "final"
def group(n):
    s = short(n)
    if s.startswith("data_"): return "data"
    if s in ("base", "final"): return s
    if s.startswith(("defs", "source", "lowered")): return "readback"
    return "part"
if cmd == "names":
    for g in ("data", "base", "part", "readback", "final"):
        print(g, [short(n) for n, _ in mods if group(n) == g])
    sys.exit()
out, want = sys.argv[3], sys.argv[4:]
SHARDS = 12
parts = [n for n, _ in mods if group(n) == "part"]
# the largest texts first, spread in turn
parts.sort(key=lambda n: -os.path.getsize(f"{d}/{n}.lean"))
shard = {n: str(i % SHARDS) for i, n in enumerate(parts)}
todo = [n for n, _ in mods if group(n) in want or shard.get(n) in want]
env = dict(os.environ, LEAN_PATH=d)
t0 = time.time()
LIMIT = 330 * 60 - 60
bad = 0
if cmd == "run":
    tsv = open(f"{out}/times-{'-'.join(want)}.tsv", "w")
    for n in todo:
        r = subprocess.run(["/usr/bin/time", "-f", "%e %U %S %M", "-o", "/tmp/t", "lake", "env", "lean", "-R", d,
                            "-o", f"{d}/{n}.olean", f"{d}/{n}.lean"], env=env, capture_output=True, text=True)
        log = r.stdout + r.stderr
        open(f"{out}/{short(n)}.log", "w").write(log)
        w, u, s, m = open("/tmp/t").read().split("\n")[-2].split()
        o = f"{d}/{n}.olean"
        line = f"{short(n)}\t{w}\t{float(u)+float(s):.0f}\t{int(m)/1048576:.1f}\t{os.path.getsize(f'{d}/{n}.lean')}\t{os.path.getsize(o) if os.path.exists(o) else 0}\t{r.returncode}"
        print(line, flush=True); print(line, file=tsv, flush=True)
        if r.returncode: print(log[:1500], flush=True); bad += 1
    sys.exit(1 if bad and want != ["readback"] else 0)
if cmd == "measure":
    script = ".lake/packages/lean-svm/scripts/cert-scale/measure.lean"
    env["MEASURE_NO_RECHECK"] = "1"
    for n in todo:
        r = subprocess.run(["lake", "env", "lean", "--run", script, f"{d}/{n}.lean"], env=env, capture_output=True, text=True)
        open(f"{out}/{short(n)}.measure", "w").write(r.stdout + r.stderr)
        lines = []
        for l in (r.stdout + r.stderr).splitlines():
            m = re.match(r"cmd \[(.*?)\] (\d+) ms cpu (\d+) ms rss (\d+)", l)
            if m: lines.append((int(m[2]), int(m[4]), m[1].replace(final + ".", "")[:90]))
            elif not l.startswith("cmd"): print("   ", l[:200])
        json.dump(lines, open(f"{out}/{short(n)}.cmds.json", "w"))
        print("==", short(n), "commands", len(lines), "sum s", sum(x[0] for x in lines) // 1000, flush=True)
        for x in sorted(lines, reverse=True)[:12]: print(f"   {x[0]/1000:8.1f} s  rss after {x[1]/1024:5.1f} GB  {x[2]}", flush=True)
if cmd == "diag":
    # What the kernel unfolds in the dearest theorem of each module: the module with that theorem alone and all definitions.
    for n in todo:
        f = f"{out}/{short(n)}.cmds.json"
        if not os.path.exists(f): continue
        thm = sorted((x for x in json.load(open(f))), reverse=True)
        src = open(f"{d}/{n}.lean").read()
        blocks = re.split(r"\n(?=theorem |def |end )", src)
        for ms, _, names in thm[:1]:
            name = names.split(",")[0].strip()
            hit = [b for b in blocks if b.startswith(f"theorem {name} ") or b.startswith(f"theorem {name}\n")]
            if not hit or ms < 5000: print("--", short(n), "nothing for", name); continue
            keep = [b for b in blocks if not b.startswith("theorem ") or b is hit[0]]
            keep = ["set_option Elab.async false\nset_option diagnostics true\nset_option diagnostics.threshold 2000\n" + b if b is hit[0] else b for b in keep]
            t = f"{d}/diag_{short(n)}.lean"; open(t, "w").write("\n".join(keep))
            t1 = time.time()
            r = subprocess.run(["lake", "env", "lean", t], env=env, capture_output=True, text=True)
            open(f"{out}/{short(n)}.diag", "w").write(r.stdout + r.stderr)
            print(f"-- {short(n)} {name} {ms/1000:.0f} s, with diagnostics {time.time()-t1:.0f} s")
            k = r.stdout.find("[kernel]"); print(r.stdout[k:k+3500] if k >= 0 else r.stdout[:1500], flush=True)
