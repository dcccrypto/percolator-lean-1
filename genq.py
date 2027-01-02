# genq.py SEED COUNT MODULE OUT.lean CASES: random programs in the query language: nested branches, each side a read, a sum, a check or a helper's call, and steps after them
import random, sys, subprocess, os
seed, count, mod, out, cases = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], sys.argv[4], sys.argv[5]
R = random.Random(seed ^ 0x5157)
H = '''@[noinline] def more (k v : UInt64) : SolanaM Unit := SolanaM.require (v > k) 7
@[noinline] def less (v k : UInt64) : SolanaM Unit := SolanaM.require (v < k) 8
@[noinline] def odd (v : UInt64) : SolanaM Unit := SolanaM.require (v &&& 1 == 1) 9
'''
class C:
    n = 0
def new(): C.n += 1; return f'v{C.n}'
def num(vs): return R.choice(vs) if vs and R.random() < .75 else f'({R.choice([0, 1, 2, 5, 255, 2**32, 2**63, 2**64 - 1])} : UInt64)'
def ex(vs, d=0):
    if d > 1 or R.random() < .4: return num(vs)
    return f'({ex(vs, d + 1)} {R.choice(["+", "-", "*", "&&&", "|||", "^^^"])} {ex(vs, d + 1)})'
def cond(vs):
    v = R.choice(vs) if vs else '(0 : UInt64)'
    return R.choice([f'({v} == {R.choice([0, 1, 2])})', f'({v} != 0)', f'(decide ({v} > {R.choice([0, 1, 5, 255])}))', f'({v} &&& {R.choice([1, 2, 7])} == 0)', f'(decide ({num(vs)} < {num(vs)}))'])
def o8(): return 8 * R.randrange(0, 24) if R.random() < .9 else R.randrange(0, 180)
def call(vs):
    e = R.choice([2, 2, 2, 1]); v, k = num(vs), R.choice([0, 0, 1, 2])
    t = R.randrange(3)
    if t == 0: return f'(((Scalar.require ({v} > {k}) 7).specialize (more {k} {v}) rfl).query)'
    if t == 1: return f'(((Scalar.require ({v} < {2**64 - 1 - k}) 8).specialize (less {v} {2**64 - 1 - k}) rfl).query)'
    return f'(((Scalar.require ({v} &&& 1 == 1) 9).specialize (odd {v}) rfl).query)' if e == 1 else f'(check ({v} != 78) 3)'
def val(vs, ind, d):  # a query that gives a word, as an expression
    r = R.random()
    if r < .34: return f'(word {R.randrange(2)} {o8()})'
    if r < .44: return f'(Query.pure {ex(vs)})'
    if r < .50: return f'(satAdd {num(vs)} {num(vs)})'
    if r < .54: return f'({R.choice(["add", "sub"])} {num(vs)} {num(vs)})'
    if r < .58: return f'(Query.min {num(vs)} {num(vs)})'
    if r < .61: return f'({R.choice(["size", "lamports"])} {R.randrange(2)})'
    if r < .78 and d < 3: return branch(vs, ind, d, 'w')
    b, t = do(vs, ind + '  ', R.randrange(1, 3), d + 1); return f'(do\n{b}{ind}  return {ex(t)})'
def unit(vs, ind, d):
    r = R.random()
    if r < .5: return call(vs)
    if r < .6: return '(Query.pure ())'
    if r < .7 and d < 3: return branch(vs, ind, d, 'u')
    if r < .8: return f'(check {cond(vs)} {R.randrange(1, 60)})'
    b, t = do(vs, ind + '  ', R.randrange(1, 3), d + 1); return f'(do\n{b}{ind}  {call(t)})'
def pair(vs, ind, d):
    b, t = do(vs, ind + '  ', R.randrange(0, 3), d + 1); return f'(do\n{b}{ind}  return ({ex(t)}, {ex(t)}))'
def branch(vs, ind, d, k):
    f = {'w': val, 'u': unit, 'p': pair}[k]; i2 = ind + '    '
    return f'(Query.branch {cond(vs)}\n{i2}{f(vs, i2, d + 1)}\n{i2}{f(vs, i2, d + 1)})'
def do(vs, ind, n, d):
    vs, s = list(vs), ''
    for _ in range(n):
        r = R.random()
        if r < .2: v = new(); s += f'{ind}let {v} ← word {R.randrange(2)} {o8()}\n'; vs.append(v)
        elif r < .26: v = new(); w, c = R.choice([('byte', 'toUInt64'), ('tag', 'toUInt64'), ('u16', 'toUInt64')]); s += f'{ind}let {v}r ← {w} {R.randrange(2)} {o8()}\n{ind}let {v} := {v}r.{c}\n'; vs.append(v)
        elif r < .34: v = new(); s += f'{ind}let {v} := {ex(vs)}\n'; vs.append(v)
        elif r < .40: s += f'{ind}check ({num(vs)} != 77) {R.randrange(1, 60)}\n'
        elif r < .46: s += f'{ind}{call(vs)}\n'
        elif d >= 3: continue
        elif r < .68: s += f'{ind}{branch(vs, ind, d, "u")}\n'
        elif r < .90: v = new(); s += f'{ind}let {v} ← {branch(vs, ind, d, "w")}\n'; vs.append(v)
        else: v = new(); s += f'{ind}let ({v}, {v}y) ← {branch(vs, ind, d, "p")}\n'; vs += [v, v + 'y']
    return s, vs
res, names = '', []
for i in range(count):
    n = f'p{seed}_{i}'; names.append(n); C.n = 0
    b, vs = do([], '  ', R.randrange(3, 9), 0)
    res += f'-- {n}\n@[inline] def {n}_q : Query (Fin 2) 0 (UInt64 × UInt64) := do\n  let v0 ← word 0 {o8()}\n' + b + f'  return ({ex(vs + ["v0"])}, {R.choice((vs + ["v0"])[-3:])})\n'
    res += f'''def {n} (input : Ptr) : SolanaM Unit := do
  let (a0, a1, ix, pid) ← Input.parse2 input
  let n0 ← AccountView.dataLen a0
  SolanaM.require (n0 >= 256) 1
  let n1 ← AccountView.dataLen a1
  SolanaM.require (n1 >= 256) 2
  let (x, y) ← {n}_q.run (Cursor.fixed (LeanSVM.Verify.DslEvent.slot2 a0 a1) ix pid)
  let d := a0 + ABI.accDataOffset
  storeU64 d 200 x
  storeU64 d 208 y
  log64 x y 0 0 0

'''
open(out, 'w').write(f'import LeanSVM\nimport LeanSVM.Verify\nset_option autoImplicit false\nset_option linter.all false\nset_option maxRecDepth 30000\nopen LeanSVM LeanSVM.Input\nopen LeanSVM.Verify (Query)\nopen LeanSVM.Verify.Query\nnamespace Gen.{mod}\n{H}\n{res}\nend Gen.{mod}\n')
open(out + '.names', 'w').write('\n'.join(names) + '\n')
subprocess.run([sys.executable, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'gen.py'), str(seed), '1', 'X', out + '.x', cases], check=True)
