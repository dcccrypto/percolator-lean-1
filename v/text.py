# text.py CACHE OUT: every line of every certificate module that is not its header, footer or imports
import os, re, sys
root, out = sys.argv[1], sys.argv[2]
rows = []; certs = mods = 0
for sha in sorted(os.listdir(root)):
    for run in sorted(os.listdir(f'{root}/{sha}')):
        d = f'{root}/{sha}/{run}'; entry = re.sub(r'_[0-9]+$', '', run); certs += 1
        for f in sorted(os.listdir(d)):
            if not f.endswith('.lean'): continue
            mods += 1
            ls = [re.sub(r'LsvmKernelCert_[0-9a-f]+', 'CERT', l) for l in open(f'{d}/{f}').read().split('\n')]
            h = ls.index('namespace CERT')
            body = [l for l in ls[h + 1:] if l and l not in ('end CERT', 'set_option Elab.async false')]
            rows += [f'{entry}\t{sha}\t{l}' for l in body]
            rows += [f'{entry}\t{sha}\tHEADER\t{l}' for l in sorted(set(ls[:h + 1])) if l and not l.startswith('import ')]
# A header repeats with each module: keep each of its lines once per certificate.
body = sorted(r for r in rows if '\tHEADER\t' not in r); head = sorted({r for r in rows if '\tHEADER\t' in r})
open(out, 'w').write('\n'.join(body + head) + '\n')
print(f'certs={certs} modules={mods} body_lines={len(body)} header_lines={len(head)}')
