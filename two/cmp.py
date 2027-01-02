import sys,re,collections
a,b=[{l.split('\t')[0]:l.rstrip('\n').split('\t') for l in open(f)} for f in sys.argv[1:3]]
c=collections.Counter(); ex={}; ok=0
names="rich poor s1 s2 new1 new2 nonce dA dA2 dB dAbig sysdata nobody incin A B system token cb rent recent clock noexec natloader missing ta1 ta2 mint v3".split()
g=lambda s: re.sub(r'\d+','#',s)
for n in sorted(set(a)&set(b),key=int):
    x,y=a[n],b[n]; ok+=x[1]=='ok'
    if y[1].startswith('panic'): k='0 Mollusk '+g(y[1])[:150]+' | LiteSVM '+g(x[1])
    elif (x[1]=='ok')!=(y[1]=='ok'): k='1 LiteSVM %s | Mollusk %s'%(g(x[1]),g(y[1]))
    elif x[1]=='ok' and x[4]!=y[4]: k='2 accounts '+' '.join(names[i] for i,(p,q) in enumerate(zip(x[4].split(' '),y[4].split(' '))) if p!=q)
    elif x[1]!=y[1]: k='3 LiteSVM %s | Mollusk %s'%(g(x[1]),g(y[1]))
    elif x[1]=='ok' and x[2]!=y[2]: k='4 units'
    elif x[1]=='ok' and x[3]!=y[3]: k='5 return data'
    else: continue
    c[k]+=1; ex.setdefault(k,[]).append(n)
print(len(set(a)&set(b)),'transactions,',ok,'accepted by LiteSVM')
for k in sorted(c): print(c[k],'x',k,'| cases',' '.join(ex[k][:4]))
open('cases','w').write('\n'.join(ex[k][0] for k in sorted(c)))
