# gen.py SEED COUNT MODULE OUT.lean CASES: random SolanaM programs around copies, compares, branches, loops, buffers and helpers
import random, sys
seed, count, mod, out, cases = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], sys.argv[4], sys.argv[5]
R = random.Random(seed)
BIG = len(sys.argv) > 6  # big buffers, buffers in loops, pointers given back by helpers or kept in memory
DEC = """termination_by k.toNat
decreasing_by
  all_goals
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hpos : 0 < k.toNat := by
      have hne : k.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp (by rw [hz]; rfl))
      omega
    change (k - 1).toNat < k.toNat
    rw [UInt64.toNat_sub_of_le, h1]
    · omega
    · exact UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)
"""
W = {8: 'U8', 16: 'U16', 32: 'U32', 64: 'U64'}
CONST = [0, 1, 2, 3, 7, 8, 9, 15, 16, 31, 32, 63, 64, 100, 255, 256, 65535, 65536, 2**31 - 1, 2**31, 2**32 - 1, 2**32, 2**63 - 1, 2**63, 2**64 - 1, 2**64 - 8]
class P:
    def __init__(s, name):
        s.name, s.defs, s.n, s.helpers, s.evil = name, [], 0, [], False
        s.calls = 0
    def fresh(s, p='v'):
        s.n += 1
        return f'{p}{s.n}'
class Ctx:
    def __init__(s, p, regs, vars, depth, helpers, inloop=False, alloc=True):
        s.p, s.regs, s.vars, s.depth, s.helpers, s.inloop, s.alloc = p, list(regs), list(vars), depth, helpers, inloop, alloc
    def sub(s):
        return Ctx(s.p, s.regs, s.vars, s.depth + 1, s.helpers, s.inloop, False)
def const():
    return R.choice(CONST) if R.random() < .6 else R.randrange(0, 300) if R.random() < .7 else R.getrandbits(64)
def expr(c, d=0):
    if d > 2 or R.random() < .35:
        return R.choice(c.vars) if c.vars and R.random() < .75 else f'({const()} : UInt64)'
    k = R.randrange(16)
    a = expr(c, d + 1)
    if k < 9:
        return f'({a} {R.choice(["+", "-", "*", "&&&", "|||", "^^^", "+", "-", "+"])} {expr(c, d + 1)})'
    if k == 9: return f'({a} {R.choice(["<<<", ">>>"])} {R.randrange(0, 64)})'
    if k == 10: return f'({a} {R.choice(["/", "%"])} ({expr(c, d + 1)} ||| ({R.choice([1, 8, 255])} : UInt64)))'
    if k == 11: return f'({a}.to{R.choice(["UInt8", "UInt16", "UInt32"])}.toUInt64)'
    if k == 12: return f'(if {cond(c, d + 1)} then {a} else {expr(c, d + 1)})'
    if k == 13: return f'(min {a} {expr(c, d + 1)})'
    if k == 14:
        t = R.choice(['UInt8', 'UInt16', 'UInt32'])
        return f'(({a}.to{t} {R.choice(["+", "-", "*", "&&&", "^^^"])} {expr(c, d + 1)}.to{t}).toUInt64)'
    return f'({a} {R.choice(["<<<", ">>>"])} ({expr(c, d + 1)} &&& 63))'
def cond(c, d=0):
    a, b = expr(c, d + 1), expr(c, d + 1)
    s = f'({a} {R.choice(["==", "!=", "==", "<", "<=", ">", ">="])} {b})'
    if '==' not in s[:] and '!=' not in s: s = f'(decide {s})'
    r = R.random()
    if d < 2 and r < .12: return f'({s} {R.choice(["&&", "||"])} {cond(c, d + 1)})'
    if r < .16: return f'(!{s})'
    return s
def simple(c):  # a condition that the cases reach on both sides
    v = R.choice(c.vars) if c.vars else '(0 : UInt64)'
    return R.choice([f'({v} == {R.choice([0, 1, 2])})', f'(decide ({v} > {R.choice([0, 1, 5, 255, 2**32])}))', f'({v} &&& {R.choice([1, 2, 7])} == 0)', cond(c, 1)])
def place(c, w, want=None):  # an address with w bytes inside a region
    regs = [r for r in c.regs if r[1] >= w and (want is None or r[2] == want)]
    if not regs: regs = [r for r in c.regs if r[1] >= w]
    b, size, kind = R.choice(regs)
    room = size - w
    if kind == 'stack' and R.random() < .015:
        c.p.evil = True
        room += R.choice([1, 4, 8])
    if c.vars and R.random() < .35:
        m = 1
        while m * 2 - 1 <= room: m *= 2
        m -= 1
        if R.random() < .6: m &= ~7
        if m: return f'({b} + ({R.choice(c.vars)} &&& {m}))'
    o = R.randrange(0, room + 1)
    if R.random() < .75: o &= ~7
    return f'({b} + {o})'
def size(c, cap):  # a length of at most cap bytes: text, cap
    r = R.random()
    if r < .55 or not c.vars:
        n = R.choice([0, 1, 2, 4, 7, 8, 9, 16, 24, 31, 32, 33, 40, 64]); n = min(n, cap)
        return f'({n} : UInt64)', n
    m = R.choice([3, 7, 8, 15, 16, 24, 31, 32, 63]); m = min(m, cap)
    v = R.choice(c.vars)
    return R.choice([(f'(min {v} {m})', m), (f'({v} % {m + 1})', m), (f'({v} &&& {m})', m)])
def load(c, ind):
    w = R.choice([8, 16, 32, 64, 64, 64]); v = c.p.fresh()
    t = f'{ind}let {v} ← load{W[w]} {place(c, w // 8)}\n'
    if w < 64:
        x = c.p.fresh(); t += f'{ind}let {x} := {v}.toUInt64\n'; v = x
    c.vars.append(v)
    return t
def store(c, ind):
    w = R.choice([8, 16, 32, 64, 64, 64]); e = expr(c)
    if w < 64: e = f'{e}.toUInt{w}'
    return f'{ind}store{W[w]} {place(c, w // 8)} 0 {e}\n'
def biggest(c): return max(r[1] for r in c.regs)
def fits(c, h): return all(x == 'u' or x <= biggest(c) for x in h[1])
def call(c, ind, unit=False):
    hs = [h for h in c.helpers if (h[2] == 'Unit') == unit and not h[2].startswith('Ptr') and fits(c, h)]
    if not hs: return None
    name, sig, ret = R.choice(hs)
    args = ' '.join(f'({expr(c, 1)})' if s == 'u' else place(c, s) for s in sig)
    if unit: return f'{ind}{name} {args}\n'
    v = c.p.fresh()
    if ret == 'Bool':
        t = f'{ind}let b{v} ← {name} {args}\n{ind}let {v} := if b{v} then {R.choice([1, 3, 2**32])} else ({const()} : UInt64)\n'
    elif ret == 'Pair':
        t = f'{ind}let ({v}, {v}y) ← {name} {args}\n'; c.vars.append(v + 'y')
    else: t = f'{ind}let {v} ← {name} {args}\n'
    c.vars.append(v)
    return t
def block(c, ind, n, tail=None):  # n statements, then what the block gives
    s = ''.join(stmt(c, ind) for _ in range(n))
    if tail == 'u64':
        r = R.random()
        if r < .25:
            s += f'{ind}loadU64 {place(c, 8)}\n'
        elif r < .4 and any(h[2] == 'UInt64' and fits(c, h) for h in c.helpers):
            h = R.choice([h for h in c.helpers if h[2] == 'UInt64' and fits(c, h)])
            s += f'{ind}{h[0]} ' + ' '.join(f'({expr(c, 1)})' if x == 'u' else place(c, x) for x in h[1]) + '\n'
        elif r < .42: s += f'{ind}SolanaM.fail {R.randrange(1, 90)}\n'
        else: s += f'{ind}return {expr(c)}\n'
    elif tail == 'pair': s += f'{ind}return ({expr(c)}, {expr(c)})\n'
    elif tail == 'unit':
        t = call(c, ind, True) if R.random() < .5 else None
        r = R.random()
        s += t or (store(c, ind) if r < .6 else f'{ind}SolanaM.require {simple(c)} {R.randrange(1, 90)}\n' if r < .7 else f'{ind}pure ()\n' if r < .97 else f'{ind}SolanaM.fail {R.randrange(1, 90)}\n')
    return s
def bigstmt(c, ind):
    f = c.p.fresh; k = R.randrange(10)
    st = [r for r in c.regs if r[2] == 'stack']
    if k < 4:
        z = R.choice([8, 16, 24, 40, 64, 200, 512, 1024, 2048, 4096, 8192]); b = f('b')
        t = f'{ind}let {b} ← stackAlloc {z}\n'; c.regs.append((b, z, 'stack'))
        if R.random() < .7: t += f'{ind}storeU64 ({b} + {8 * R.randrange(0, z // 8)}) 0 {expr(c)}\n'
        return t
    if k < 8 and st:  # a pointer kept in a buffer, perhaps moved by a copy, then used
        h = R.choice(st); q = f('q'); x = R.choice(c.regs); o = 8 * R.randrange(0, h[1] // 8)
        t = f'{ind}storeU64 ({h[0]} + {o}) 0 {x[0]}\n'
        if R.random() < .3: t += store(c, ind)
        if R.random() < .4:
            g = R.choice(st); u = 8 * R.randrange(0, g[1] // 8)
            t += f'{ind}memcpy ({g[0]} + {u}) ({h[0]} + {o}) (8 : UInt64)\n'; h, o = g, u
        t += f'{ind}let {q} ← loadU64 ({h[0]} + {o})\n'; c.regs.append((q, x[1], x[2] if x[2] == 'acc' else 'ptr')); return t
    ps = [h for h in c.helpers if h[2].startswith('Ptr') and fits(c, h)]
    if ps:
        name, sig, ret = R.choice(ps); q = f('q')
        args = ' '.join(f'({expr(c, 1)})' if s == 'u' else place(c, s) for s in sig)
        c.regs.append((q, int(ret[3:]), 'ptr')); return f'{ind}let {q} ← {name} {args}\n'
    return load(c, ind)
def stmt(c, ind):
    if BIG and c.depth < 3 and R.random() < .22: return bigstmt(c, ind)
    k = R.randrange(100)
    f = c.p.fresh
    if k < 14: return load(c, ind)
    if k < 26: return store(c, ind)
    if k < 32:
        v = f(); t = f'{ind}let {v} := {expr(c)}\n'; c.vars.append(v); return t
    if k < 45:  # copy
        n, cap = size(c, min(64, biggest(c)))
        cap = max(cap, 1)
        if R.random() < .3:  # the two ranges near each other
            b = R.choice([r for r in c.regs if r[1] >= cap]); o = R.randrange(0, b[1] - cap + 1); p = max(0, min(b[1] - cap, o + R.choice([-cap, cap, cap - 1, 1 - cap, 8, -8, 0])))
            if R.random() < .8: o, p = o & ~7, p & ~7
            return f'{ind}memcpy ({b[0]} + {o}) ({b[0]} + {p}) {n}\n'
        return f'{ind}memcpy {place(c, cap)} {place(c, cap)} {n}\n'
    if k < 54:  # compare
        n, cap = size(c, min(64, biggest(c))); cap = max(cap, 1)
        v = f()
        room = [r for r in c.regs if r[1] >= 8]
        b = R.choice(room); res = f'({b[0]} + {8 * R.randrange(0, b[1] // 8)})'
        t = f'{ind}sysMemcmp {place(c, cap)} {place(c, cap)} {n} {res}\n'
        if R.random() < .2: t += stmt(c, ind)
        t += f'{ind}let {v}w ← loadU32 {res}\n{ind}let {v} := {v}w.toUInt64\n'; c.vars.append(v)
        return t
    if k < 57:
        n, cap = size(c, min(64, biggest(c)))
        return f'{ind}memset {place(c, max(cap, 1))} {expr(c, 1)} {n}\n'
    if k < 59: return f'{ind}logComputeUnits\n'
    if k < 62: return f'{ind}log64 {" ".join(expr(c, 2) for _ in range(5))}\n'
    if k < 67: return f'{ind}SolanaM.require {R.choice([simple(c)] + ["(" + R.choice(c.vars or ["(1 : UInt64)"]) + " != 77)"] * 5)} {R.randrange(1, 90)}\n'
    if k < 75: return call(c, ind) or load(c, ind)
    if k < 78: return call(c, ind, True) or store(c, ind)
    if c.depth >= 3: return load(c, ind)
    if k < 84:
        a, b = c.sub(), c.sub()
        t = f'{ind}if {simple(c)} then\n' + block(a, ind + '  ', R.randrange(0, 3), 'unit')
        return t + f'{ind}else\n' + block(b, ind + '  ', R.randrange(0, 3), 'unit')
    if k < 92:
        v = f(); a, b = c.sub(), c.sub()
        t = f'{ind}let {v} ← if {simple(c)} then (do\n' + block(a, ind + '    ', R.randrange(0, 3), 'u64').rstrip('\n') + ')\n'
        t += f'{ind}  else (do\n' + block(b, ind + '    ', R.randrange(0, 3), 'u64').rstrip('\n') + ' : SolanaM UInt64)\n'
        c.vars.append(v); return t
    if k < 95:
        v = f(); a, b = c.sub(), c.sub()
        t = f'{ind}let ({v}, {v}y) ← if {simple(c)} then (do\n' + block(a, ind + '    ', R.randrange(0, 2), 'pair').rstrip('\n') + ')\n'
        t += f'{ind}  else (do\n' + block(b, ind + '    ', R.randrange(0, 2), 'pair').rstrip('\n') + ' : SolanaM (UInt64 × UInt64))\n'
        c.vars += [v, v + 'y']; return t
    if k < 98:  # a pointer from one of two places
        w = R.choice([x for x in [8, 16, 32] if x <= biggest(c)]); q = f('q')
        t = f'{ind}let {q} := if {simple(c)} then {place(c, w)} else {place(c, w)}\n'
        c.regs.append((q, w, 'ptr')); return t
    return f'{ind}let _ ← getClock {buf40(c)}\n' if buf40(c) else load(c, ind)
def buf40(c):
    for b, s, k in c.regs:
        if k == 'stack' and s >= 40: return b
def helper(p, i, lower):
    sig = R.choice([['u'], ['u', 'u'], [32], [32, 'u'], [64, 'u', 'u'], [16, 16, 'u']])
    ret = R.choice(['UInt64', 'UInt64', 'Unit', 'Unit', 'Bool', 'Pair'] + ['Ptr'] * (3 * BIG))
    ps, regs, vs = [], [], []
    for j, s in enumerate(sig):
        if s == 'u': ps.append(f'(x{j} : UInt64)'); vs.append(f'x{j}')
        else: ps.append(f'(p{j} : Ptr)'); regs.append((f'p{j}', s, 'ptr'))
    name = f'{p.name}_h{i}'
    body = ''
    if R.random() < .45 or not regs:
        s = R.choice([8, 16, 32, 64] + [256, 1000, 2048, 4096, 8192] * BIG); body += f'  let b0 ← stackAlloc {s}\n'; regs.append(('b0', s, 'stack'))
        if R.random() < .5 and vs: body += f'  storeU64 b0 0 {vs[0]}\n'
    c = Ctx(p, regs, vs, 1, lower)
    if ret == 'Unit': body += block(c, '  ', R.randrange(0, 4), 'unit')
    elif ret == 'Pair': body += block(c, '  ', R.randrange(0, 4), 'pair')
    elif ret == 'Ptr':
        body += block(c, '  ', R.randrange(0, 4)); g = R.choice([r for r in c.regs if r[1] >= 8]); n = min(64, g[1]); ret = f'Ptr{n}'
        if R.random() < .3 and len(c.regs) > 1:
            g2 = R.choice([r for r in c.regs if r[1] >= 8]); n = min(n, g2[1]); ret = f'Ptr{n}'
            body += f'  if {simple(c)} then\n    return {g[0]}\n  else\n    return {g2[0]}\n'
        else: body += f'  return {g[0]}\n'
    elif ret == 'Bool': body += block(c, '  ', R.randrange(0, 4)) + f'  return {simple(c)}\n'
    else: body += block(c, '  ', R.randrange(1, 5), 'u64')
    ty = 'Ptr' if ret.startswith('Ptr') else {'Pair': '(UInt64 × UInt64)'}.get(ret, ret)
    p.defs.append(f'@[noinline] def {name} {" ".join(ps)} : SolanaM {ty} := do\n{body}')
    return (name, sig, ret)
def loop(p, i, lower):
    name = f'{p.name}_l{i}'
    c = Ctx(p, [('p0', 64, 'ptr')], ['x0', 'k', 'a'], 2, lower, True)
    body = block(c, '    ', R.randrange(1, 4))
    step = R.choice(['p0', 'p0', 'p0 + 8'])
    if step == 'p0 + 8': pass
    p.defs.append(f'def {name}_go (p0 : Ptr) (x0 k a : UInt64) : SolanaM UInt64 := do\n  if h : k = 0 then\n    return a\n  else\n{body}    {name}_go ({step}) {expr(c)} (k - 1) {expr(c)}\n{DEC}')
    # 64 bytes stay in reach of eight steps of 8 bytes: the caller gives 128
    p.defs.append(f'@[{R.choice(["inline", "noinline"])}] def {name} (p0 : Ptr) (x0 n : UInt64) : SolanaM UInt64 :=\n  {name}_go p0 x0 (n &&& {R.choice([1, 3, 7] + [15, 31, 63] * BIG) if step == 'p0' else R.choice([1, 3, 7])}) 0\n')
    return (name, [128, 'u', 'u'], 'UInt64')
def program(name):
    p = P(name); hs = []
    for i in range(R.choice([0, 1, 1, 2, 2, 3])):
        if R.random() < .3: hs.append(loop(p, i, hs))
        else: hs.append(helper(p, i, hs))
    s = f'  let (acc, acc2, _, _) ← Input.parse2 input\n  let n0 ← AccountView.dataLen acc\n  SolanaM.require (n0 >= 256) 1\n  let n1 ← AccountView.dataLen acc2\n  SolanaM.require (n1 >= 256) 2\n'
    s += f'  let d := acc + ABI.accDataOffset\n  let e := acc2 + ABI.accDataOffset\n'
    c = Ctx(p, [('d', 256, 'acc'), ('e', 256, 'acc')], [], 0, hs)
    for j in range(R.choice([0, 1, 1, 2, 3])):
        z = R.choice([8, 16, 32, 40, 64, 128] + [512, 1000, 4096] * BIG); s += f'  let b{j} ← stackAlloc {z}\n'; c.regs.append((f'b{j}', z, 'stack'))
    for j in range(2): s += load(c, '  ')
    for j in range(R.randrange(3, 11)): s += stmt(c, '  ')
    vs = c.vars[-6:]
    for j, v in enumerate(vs): s += f'  storeU64 d {192 + 8 * j} {v}\n' if R.random() < .8 else ''
    r = R.choice(c.regs)
    s += f'  setReturnData {r[0]} {min(r[1], 64)}\n'
    p.defs.append(f'def {name} (input : Ptr) : SolanaM Unit := do\n{s}')
    return p
res, names = '', []
for i in range(count):
    p = program(f'p{seed}_{i}')
    names.append(p.name + (' evil' if p.evil else ''))
    res += f'-- {p.name}\n' + '\n'.join(p.defs) + '\n'
open(out, 'w').write(f'import LeanSVM\nset_option autoImplicit false\nset_option linter.all false\nset_option maxRecDepth 4000\nopen LeanSVM\nnamespace Gen.{mod}\n\n{res}\nend Gen.{mod}\n')
open(out + '.names', 'w').write('\n'.join(names) + '\n')
def words(n):
    o = b''
    for _ in range(n // 8):
        k = R.randrange(10)
        v = R.choice(CONST) if k < 4 else R.randrange(0, 4) if k < 7 else R.randrange(0, 300) if k < 8 else R.getrandbits(64) if k < 9 else int.from_bytes(bytes([R.choice([0, 1, 255])] * 8), 'little')
        o += v.to_bytes(8, 'little')
    return o
with open(cases, 'w') as f:
    for i in range(24):
        a, b = words(256), words(256)
        if i % 3 == 0: b = a[:128] + b[128:]
        f.write(a.hex() + ' ' + b.hex() + '\n')
