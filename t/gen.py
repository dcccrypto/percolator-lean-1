import sys
src=open(sys.argv[1]).read()
def rep(a,b,n=1):
    global src
    assert src.count(a)==n,(a,src.count(a)); src=src.replace(a,b)
i=src.index("structure Context where")
body=src[i:]
j=body.index("public def specialize : Pass where")
body=body[:j]
src=body
rep("end Specialize\n","")
rep("namespace Collector","namespace Collector")
hdr=open(sys.argv[2]).read()
# hook
rep("    assert! !key.hasLooseBVars\n","    let (k1, k2) ← keys2 params decls declName us argMask\n    assert! !key.hasLooseBVars\n")
rep("""      trace[Compiler.specialize.step] "cached: {declName}"\n""","""      trace[Compiler.specialize.step] "cached: {declName}"\n      report "R" specEntry.declName declName key k1 k2 argMask\n""")
rep("      cacheSpec key specDecl.name\n","      cacheSpec key specDecl.name\n      report \"N\" specEntry.declName specDecl.name key k1 k2 argMask\n")
rep("if let some declName ← findSpecCache? key then","if let some declName ← Specialize.findSpecCache? key then")
rep("      cacheSpec key specDecl.name","      Specialize.cacheSpec key specDecl.name")
rep("← Specialize.paramsToGroundVars","← paramsToGroundVars")
# the hook for the key needs expandCodeDecls etc. defined: put it before mkSpecDecl
k=src.index("open Internalize in\n")
src=src[:k]+open(sys.argv[3]).read()+"\n"+src[k:]
open(sys.argv[4],"w").write(hdr+src+open(sys.argv[5]).read())
