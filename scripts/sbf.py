import struct,sys,collections
OPS={0x07:'add',0x0f:'add',0x17:'sub',0x1f:'sub',0x27:'mul',0x2f:'mul',0x37:'div',0x3f:'div',0x47:'or',0x4f:'or',0x57:'and',0x5f:'and',0x67:'lsh',0x6f:'lsh',0x77:'rsh',0x7f:'rsh',0x87:'neg',0x97:'mod',0x9f:'mod',0xa7:'xor',0xaf:'xor',0xb7:'mov',0xbf:'mov',0xc7:'arsh',0xcf:'arsh'}
J={0x05:'ja',0x15:'jeq',0x1d:'jeq',0x25:'jgt',0x2d:'jgt',0x35:'jge',0x3d:'jge',0x45:'jset',0x4d:'jset',0x55:'jne',0x5d:'jne',0x65:'jsgt',0x6d:'jsgt',0x75:'jsge',0x7d:'jsge',0xa5:'jlt',0xad:'jlt',0xb5:'jle',0xbd:'jle',0xc5:'jslt',0xcd:'jslt',0xd5:'jsle',0xdd:'jsle'}
LD={0x61:'ldxw',0x69:'ldxh',0x71:'ldxb',0x79:'ldxdw'}
ST={0x62:'stw',0x6a:'sth',0x72:'stb',0x7a:'stdw'}
SX={0x63:'stxw',0x6b:'stxh',0x73:'stxb',0x7b:'stxdw'}
class I: pass
def text(path):
    b=open(path,'rb').read()
    phoff=struct.unpack_from('<Q',b,32)[0]; n=struct.unpack_from('<H',b,56)[0]
    for i in range(n):
        t,fl,off,va,pa,fs,ms,al=struct.unpack_from('<IIQQQQQQ',b,phoff+56*i)
        if fl&1: return b[off:off+fs]
def dis(path):
    t=text(path); out=[]
    k=0
    while k<len(t)//8:
        op,rg,off,imm=struct.unpack_from('<BBhi',t,8*k); d=rg&15; s=rg>>4
        i=I(); i.pc=k; i.op=op; i.d=d; i.s=s; i.off=off; i.imm=imm; i.n=1; i.kind='alu'; i.tgt=None
        if op==0x18:
            hi=struct.unpack_from('<i',t,8*k+12)[0]; i.n=2; i.txt=f'lddw r{d}, {((hi&0xffffffff)<<32)|(imm&0xffffffff):#x}'; i.kind='lddw'
        elif op in LD: i.txt=f'{LD[op]} r{d}, [r{s}{off:+}]'; i.kind='spill_ld' if s==10 else 'ld'
        elif op in SX: i.txt=f'{SX[op]} [r{d}{off:+}], r{s}'; i.kind='spill_st' if d==10 else 'st'
        elif op in ST: i.txt=f'{ST[op]} [r{d}{off:+}], {imm}'; i.kind='spill_st' if d==10 else 'st'
        elif op in J:
            i.tgt=k+1+off; i.txt=f'{J[op]} '+('' if op==5 else f'r{d}, '+(f'r{s}' if op&8 else str(imm))+', ')+f'->{i.tgt}'; i.kind='ja' if op==5 else 'jcc'
        elif op==0x85:
            if s==1: i.tgt=k+1+imm; i.txt=f'call ->{i.tgt}'; i.kind='call'
            else: i.txt=f'syscall {imm&0xffffffff:#x}'; i.kind='syscall'
        elif op==0x95 or op==0x9d: i.txt='exit'; i.kind='exit'
        elif op in OPS: 
            i.txt=f'{OPS[op]}64 r{d}, '+(f'r{s}' if op&8 else str(imm)); 
            if op==0xbf: i.kind='mov_r'
            elif op==0xb7: i.kind='mov_i'
        elif (op|3) in OPS: i.txt=f'{OPS[op|3]}32 r{d}, '+(f'r{s}' if op&8 else str(imm))
        else: i.txt=f'?{op:#x} r{d} r{s} {off} {imm}'
        out.append(i); k+=i.n
    return out
def funcs(ins):
    st=sorted({0}|{i.tgt for i in ins if i.kind=='call'}); return st
if __name__=='__main__':
    ins=dis(sys.argv[1]); c=collections.Counter(i.kind for i in ins); n=len(ins)
    print(n, {k:f'{v} {100*v/n:.1f}%' for k,v in c.most_common()}); print(len(funcs(ins)),'functions')
