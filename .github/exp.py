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
OPEN = """set_option maxRecDepth 1000000
open _root_.LeanSVM _root_.LeanSVM.SBPF _root_.LeanSVM.Compiler _root_.LeanSVM.Compiler.OptimizeProofs
open _root_.LeanSVM.Compiler.LowerProofs _root_.LeanSVM.Compiler.ProgramRefinement _root_.LeanSVM.Compiler.MachineReplayFast
"""
TREE = OPEN + """def tab : List (VReg × Loc) → NatTrie Loc → NatTrie Loc
  | [], t => t
  | p :: ps, t => tab ps (t.insert p.2 (p.1 + 1) p.1)
"""
def sub(tag, body, limit=600, diag=False):
    r, w, m = run("sub_" + tag, (("set_option diagnostics true\nset_option diagnostics.threshold 2000\n") if diag else "") + body, limit=limit)
    k = r.stdout.find("[kernel]")
    return f"sub {tag} wall {w:.0f} s, {m:.1f} GB, exit {r.returncode} " + (r.stdout[k:k+1500] if diag and k >= 0 else (r.stdout[:500] if r.returncode not in (0, 124) else ""))
def subs(h):
    S = f"helperCertSpec_{h}"; T = " = true := by decide +kernel\n"
    ob, ls = f"{S}.orderedBlocks.toList", f"{S}.locs.reverse"
    return [(f"{h}_nothing", OPEN),
      (f"{h}_listget", OPEN + f"theorem x : ({S}.locs.all fun p => (({ls}).lookup p.1).isSome)" + T),
      (f"{h}_treeget", TREE + f"theorem x : ({S}.locs.all fun p => ((tab {S}.locs .leaf).get p.1).isSome)" + T),
      (f"{h}_cfg", OPEN + f"theorem x : checkBlocksCFG {S}.func.params {ob}" + T),
      (f"{h}_equiv", OPEN + f"theorem x : blocksLookupEquiv {S}.func.blocks.toList {ob}" + T),
      (f"{h}_funceq", OPEN + f"theorem x : decide ({S}.func = optProg.helpers[{h}]!)" + T),
      (f"{h}_any", OPEN + f"theorem x : ({S}.func.blocks.toList.all fun b => {ob}.any fun b' => decide (b = b'))" + T),
      (f"{h}_live", OPEN + f"theorem x : ({ob}.all fun b => (lookupLive {S}.inCert b.id).length ≤ 100000 && (lookupLive {S}.outCert b.id).length ≤ 100000)" + T),
      (f"{h}_livevalid", OPEN + f"theorem x : ({ob}.all fun b => (lookupLive {S}.inCert b.id).all (vregLocValidL 0 4096 {ls}))" + T),
      (f"{h}_calls", OPEN + f"theorem x : ({ob}.all fun b => b.stmts.toList.all fun s => match s with | .call _ l a => (match findHelper? optProg.helpers.toList l with | some hf => a.size == hf.params.size | none => false) | _ => true)" + T),
      (f"{h}_alloc", OPEN + f"theorem x : checkAllocCertL {S}.func {S}.orderedBlocks {S}.totalStackBytes {ls} {S}.inCert {S}.outCert" + T)]
def size(h):
    for f in glob.glob(f"{d}/{final}*.lean"):
        t = open(f).read(); i = t.find(f"def helperCertSpec_{h} ")
        if i >= 0:
            t = t[i:]; e = t.find("\ndef ", 5); t = t[:e]
            a, b, c, e = (t.find(k) for k in ("  locs :=", "  orderedBlocks :=", "  inCert :=", "  outCert :="))
            return dict(chars=len(t), regs=t[a:b].count("Loc."), blocks=t[b:c].count("params :="), stmts=t[b:c].count("Stmt."), inlive=t[c:e].count(","), outlive=t[e:].count(","))
for h in (32, 15, 53, 22, 37): print("size", h, size(h), flush=True)
ex = cf.ThreadPoolExecutor(2)
fs = [ex.submit(sub, *x) for x in subs(32) + subs(15)]
fs += [ex.submit(one, f"machHelperFast_{h}{k}") for h in (15,) for k in ("Shape", "Refine", "Code", "Piece_0", "Piece_5")]
fs += [ex.submit(sub, *x) for x in subs(22)]
fs += [ex.submit(one, f"machHelperFast_22{k}") for k in ("Shape", "Refine", "Code", "Piece_0", "Piece_17")]
for f in fs: print(f.result(), flush=True)
