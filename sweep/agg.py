import sys,re,collections,glob
rows=[]
for f in sorted(glob.glob(sys.argv[1])):
    for line in open(f):
        if line.startswith("DIV\t"):
            _,n,w,k=line.rstrip("\n").split("\t",3)
            rows.append((int(n),w,k))
# key: label | kind @slot | class | attrib | E0=.. -> E2=..
agg=collections.defaultdict(lambda: collections.defaultdict(lambda:[0,None]))
for n,w,k in rows:
    label,mk,cls,attrib,oc=[x.strip() for x in k.split(" | ")]
    kind,_,slot=mk.partition(" @")
    op=label
    kind_base=kind.replace("opswap+","")
    swap = "opswap" in kind
    m=re.match(r"ix(\d+)->op(\d+)@(.*)",slot)
    if m: slot=m.group(3)
    elif kind=="opswap": slot="-"
    eff_op=label
    key=(eff_op,cls,attrib,oc)
    d=agg[key][(kind_base,slot, "swap" if swap else "rec")]
    d[0]+=n
    if d[1] is None: d[1]=w
out=[]
for (op,cls,attrib,oc),kv in sorted(agg.items()):
    tot=sum(v[0] for v in kv.values())
    kinds=collections.Counter()
    for (kb,slot,mode),v in kv.items(): kinds[kb]+=v[0]
    slots=sorted({slot.split(".")[-1] if "." in slot else slot for (kb,slot,mode) in kv})
    wit=[v[1] for v in kv.values()][:2]
    modes=sorted({m for (_,_,m) in kv})
    print(f"{op}\t{cls}\t{attrib}\t{oc}\tn={tot}\tkinds={dict(kinds)}\tslots={slots}\tmodes={modes}\twit={wit}")
