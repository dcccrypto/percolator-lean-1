# drop.py FILE ERRORS: take the programs with an error out of FILE and FILE.names
import re, sys
f, e = sys.argv[1], open(sys.argv[2]).read(); L = open(f).read().split('\n'); bad = {int(n) for n in re.findall(r'\.lean:(\d+):\d+: error', e)}
heads = [i for i, l in enumerate(L) if re.match(r'-- p\d+_\d+$', l)] + [max(i for i, l in enumerate(L) if l.startswith('end Gen.'))]
gone, out = set(), L[:heads[0]]
for a, b in zip(heads, heads[1:]):
    if any(a < n <= b for n in bad): gone.add(L[a][3:])
    else: out += L[a:b]
open(f, 'w').write('\n'.join(out + L[heads[-1]:])); N = [n for n in open(f + '.names').read().split('\n') if n and n.split(' ')[0] not in gone]
open(f + '.names', 'w').write('\n'.join(N) + '\n'); print('DROP', *sorted(gone))
