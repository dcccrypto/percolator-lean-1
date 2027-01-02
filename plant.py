p = 'LeanSVM/Compiler/Lower.lean'; s = open(p).read()
a = '    emit (.syscall none "sol_memcpy_" #[r0, r1, r2])\n'
assert s.count(a) == 1
open(p, 'w').write(s.replace(a, '    emit (.syscall none "sol_memcpy_" #[r1, r0, r2])\n'))
