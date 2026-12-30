# measure.py OUT.json CMD..: wall, CPU, peak PSS of all lean processes together, peak RSS of one
import json, os, resource, subprocess, sys, time
def scan():
    pss = one = 0
    for p in os.listdir('/proc'):
        if not p.isdigit(): continue
        try:
            if open(f'/proc/{p}/comm').read().strip() not in ('lean', 'lean-svm'): continue
            for l in open(f'/proc/{p}/smaps_rollup'):
                k = l.split()
                if k[0] == 'Pss:': pss += int(k[1])
                elif k[0] == 'Rss:': one = max(one, int(k[1]))
        except OSError: pass
    return pss, one
t0 = time.time()
p = subprocess.Popen(sys.argv[2:])
peak = one = 0
while p.poll() is None:
    a, b = scan(); peak, one = max(peak, a), max(one, b); time.sleep(0.25)
r = resource.getrusage(resource.RUSAGE_CHILDREN)
json.dump({'rc': p.returncode, 'wall': round(time.time() - t0, 1), 'cpu': round(r.ru_utime + r.ru_stime, 1),
           'peak_pss_mb': peak // 1024, 'one_rss_mb': one // 1024}, open(sys.argv[1], 'w'))
