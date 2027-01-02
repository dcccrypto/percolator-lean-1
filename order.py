import sys
# the two lowering sites of `cert/join-order`, in an older Lower.lean
f = sys.argv[1]; t = open(f).read()
def sub(a, b):
    global t
    assert t.count(a) == 1, (a, t.count(a)); t = t.replace(a, b)
sub("import LeanSVM.Compiler.IR\n", "import LeanSVM.Compiler.IR\nimport LeanSVM.Compiler.JoinOrder\n")
sub("  | none => getDeclCore? env baseExt name\n", "  | none => getDeclCore? env baseExt name\n\nprivate def lookupOrdered? (env : Environment) (name : Name) : Option (Decl .pure) :=\n  (lookupDecl? env name).map JoinOrder.orderDecl\n")
i = t.index("-- 4. Outline pure scalar"); a = "match lookupDecl? env declName with"; j = t.index(a, i); assert j - i < 300
t = t[:j] + "match lookupOrdered? env declName with" + t[j+len(a):]
sub("let some decl := lookupDecl? env entryName\n", "let some decl := lookupOrdered? env entryName\n")
open(f, "w").write(t)
