import sys, re
s = int(sys.argv[1])
for f in sys.argv[2:]:
    L = open(f).read().split("\n"); last = -1; c = 0
    for i, l in enumerate(L):
        if c == 0 and re.match(r"(public |meta |private )*import ", l): last = i
        elif c == 0 and l.strip() in ("", "module", "prelude"): pass
        elif c > 0 or l.startswith("/-") and not l.startswith(("/--", "/-!")) or l.startswith("--"):
            c += l.count("/-") - l.count("-/")
        else: break
    if last < 0: continue
    n = f[:-5].replace("/", "_")
    L[last+1:last+1] = ["theorem Unrelated_%s_%d (a b : Nat) : a + b = b + a := by omega" % (n, k) for k in range(s)]
    open(f, "w").write("\n".join(L))
print("ok")
