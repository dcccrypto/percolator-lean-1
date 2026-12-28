"""plant.py CORE.so OUTDIR: one wrong instruction at a time in the helpers that changed, to see whether the comparison notices."""
import os,struct,sys
from sbf import dis,funcs
src,out=sys.argv[1:]; raw=open(src,'rb').read(); os.makedirs(out,exist_ok=True)
ph=struct.unpack_from('<Q',raw,32)[0]
base=next(o for t,f,o in (struct.unpack_from('<IIQ',raw,ph+56*i) for i in range(struct.unpack_from('<H',raw,56)[0])) if f&1)
ins=dis(src); st=funcs(ins)+[ins[-1].pc+1]
def put(name,i,op=None,off=None,imm=None):
    b=bytearray(raw); at=base+8*i.pc; o,r,f,m=struct.unpack_from('<BBhi',b,at)
    struct.pack_into('<BBhi',b,at,o if op is None else op,r,f if off is None else off,m if imm is None else imm)
    assert bytes(b)!=raw; open(f'{out}/{name}.so','wb').write(b); print('fault',name,'at',i.pc,i.txt)
found=set()
for a,z in zip(st,st[1:]):
    f=[i for i in ins if a<=i.pc<z]
    if len(f)>60: continue
    if len([i for i in f if i.kind=='call'])>1: continue
    is_=lambda op,imm=None: [i for i in f if i.op==op and (imm is None or i.imm==imm)]
    down,up=is_(0x07,-1),is_(0x07,1); div=is_(0x3f); mul=is_(0x2f); stores=is_(0x7a); byte=is_(0x71); word=is_(0x79); back=[i for i in f if i.tgt is not None and i.kind!='call' and a<=i.tgt<=i.pc]
    lim=is_(0xb4,-1)
    if len(stores)==8 and [i.off for i in stores]==list(range(0,64,8)):
        found.add('zero'); put('zero-last-word',stores[7],off=48); put('zero-first-word',stores[0],off=8); put('zero-skips',up[-1],imm=2)
    elif len(div)==2 and lim and len(mul)==1:
        n='ceil' if down else 'floor'; found.add(n)
        put(n+'-limit',lim[0],op=0xb7)
        if down: put('ceil-no-minus',down[0],imm=0); put('ceil-is-floor',up[-1],imm=0)
        t=[i for i in f if i.op in(0xbd,0x3d,0x2d,0xad) and i.pc>div[0].pc]
        if t: put(n+'-always-fits',t[0],op={0xbd:0x3d,0x3d:0xbd,0x2d:0xad,0xad:0x2d}[t[0].op])
    elif back and byte and down and not stores and len(f)<30:
        n='find' if word else 'count'; found.add(n); put(n+'-skips',down[-1],imm=-2)
        if not word: put('count-by-two',up[-1],imm=2)
    elif back and word and down and not byte and not stores and len(f)<30: found.add('sum'); put('sum-skips',down[-1],imm=-2)
print('helpers found:',sorted(found)); assert found=={'zero','ceil','floor','find','count','sum'},found
