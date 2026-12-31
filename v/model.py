# model.py TREE PROG W: certify with --jobs W, then compile every module alone and simulate W workers as compileAll does
import glob, json, os, re, subprocess, sys, time
tree, prog, W = sys.argv[1], sys.argv[2], int(sys.argv[3])
def sh(c): return subprocess.run(['bash', '-c', f'cd {tree}; . ../ci/v/progs.sh >/dev/null; {c}'], capture_output=True, text=True)
e = sh(f'e=$(extra {prog}); [ -z "$e" ] || lake build $e >/dev/null; rm -rf .lake/build/cert-cache; read m d < <(modof {prog}); '
       f'LEAN_PATH=$p lake env .lake/build/bin/lean-svm certify $m $d --kernel-proof --jobs {W}; echo; LEAN_PATH=$p lake env printenv LEAN_PATH; echo "$(lake env lean --print-prefix)/bin/lean"; echo $p')
assert 'kernel-proof PASS' in e.stdout, e.stdout[-3000:] + e.stderr[-3000:]
lines = e.stdout.strip().split('\n'); vprog, lean, lp = lines[-1], lines[-2], lines[-3]
d = os.path.abspath(os.path.join(tree, os.path.dirname(re.search(r'^certificate : (.*)$', e.stdout, re.M).group(1))))
names = [os.path.basename(f)[:-5] for f in glob.glob(d + '/*.lean')]
M = next(n for n in names if re.fullmatch(r'LsvmKernelCert_[0-9a-f]+', n))
kinds = ['data', 'base', 'steps', 'chunks', 'side', 'apart', 'late', 'defs', 'source', 'lowered']
def key(n):
    s = n[len(M) + 1:]; k = next(i for i, k in enumerate(kinds) if s.startswith(k)); num = re.search(r'\d+$', s)
    late = ['mach', 'text', 'textLen', 'elfForm', 'textInsns', 'elf']
    if s.startswith('late_'): return (k, late.index(s[5:]) if s[5:] in late else (99 if s[5:] != 'supplied' else 999), s)
    return (k, int(num.group()) if num else 0, s)
order = sorted((n for n in names if n != M), key=key) + [M]
needs = {n: [x for x in re.findall(r'^import (LsvmKernelCert_\S+)', open(f'{d}/{n}.lean').read(), re.M)] for n in order}
os.makedirs('/tmp/x', exist_ok=True)
for th in (1, 4):
    cost = {}
    for n in order:
        env = dict(os.environ, LEAN_PATH=d + ':' + lp, LEAN_NUM_THREADS=str(th))
        r = subprocess.run(['/usr/bin/time', '-f', '%e %M %U %S', lean, '-R', d, '-o', f'/tmp/x/{n}.olean', f'{d}/{n}.lean'],
                           env=env, capture_output=True, text=True)
        assert r.returncode == 0, (n, r.stdout[-2000:], r.stderr[-2000:])
        w, m, u, s = r.stderr.strip().split('\n')[-1].split()
        cost[n] = (float(w), int(m) // 1024, float(u) + float(s))
    for workers in sorted({W, 8, 16}):
        t = 0.0; done = set(); queue = list(order); running = []; peak = 0
        while queue or running:
            while len(running) < workers:
                n = next((n for n in queue if all(x in done for x in needs[n])), None)
                if n is None: break
                queue.remove(n); running.append((t + cost[n][0], n))
            peak = max(peak, sum(cost[n][1] for _, n in running))
            running.sort(); t, n = running.pop(0); done.add(n)
        path = {}
        def longest(n):
            if n not in path: path[n] = cost[n][0] + max((longest(x) for x in needs[n]), default=0)
            return path[n]
        for n in order: longest(n)
        top = max(order, key=lambda n: cost[n][1]); slow = max(order, key=lambda n: cost[n][0])
        print(f'MODEL {prog} tree={os.path.basename(tree)} jobs={W} threads={th} workers={workers} modules={len(order)} wall={t:.1f} '
              f'critical={max(path.values()):.1f} cpu={sum(c[2] for c in cost.values()):.0f} peak_sum_rss_mb={peak} '
              f'biggest={top[len(M)+1:] or "final"}:{cost[top][1]}MB slowest={slow[len(M)+1:] or "final"}:{cost[slow][0]:.1f}s', flush=True)
