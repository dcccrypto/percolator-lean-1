# sim.py: for each entry, compile the modules of its split certificate one at a time, then replay compileAll with N free cores
import subprocess,sys,re,glob,os,time
B='.lake/build/bin/lean-svm'; lp=subprocess.run(['lake','env','printenv','LEAN_PATH'],capture_output=True,text=True).stdout.strip()
def cert(m,e,j):
    t=time.time(); o=subprocess.run(['lake','env',B,'certify',m,e,'--kernel-proof','--jobs',str(j)],capture_output=True,text=True).stdout
    assert 'kernel-proof PASS' in o,o[-500:]
    return time.time()-t, re.search(r'^certificate : (.*)',o,re.M)[1]
def comp(f):
    d=os.path.dirname(f); t=time.time()
    r=subprocess.run(['lake','env','lean','-R',d,'-o',f[:-5]+'.olean',f],env={**os.environ,'LEAN_PATH':d+':'+lp},capture_output=True); assert r.returncode==0
    return time.time()-t
def replay(order,needs,T,n):
    queue=list(order); done=set(); run=[]; t=0
    while queue or run:
        while len(run)<n:
            x=next((q for q in queue if needs[q]<=done),None)
            if x is None: break
            queue.remove(x); run.append((t+T[x],x))
        run.sort(); t,x=run.pop(0); done.add(x)
    return t
for l in sys.stdin:
    m,e=l.split(); w1,f1=cert(m,e,1); c1=comp(f1); w8,f=cert(m,e,8); d=os.path.dirname(f); fin=os.path.basename(f)[:-5]
    names=[os.path.basename(x)[:-5] for x in glob.glob(d+'/*.lean')]; needs={n:set(re.findall(r'^import (LsvmKernelCert\S+)',open(f'{d}/{n}.lean').read(),re.M)) for n in names}
    kind=lambda n:[k for k,p in enumerate(('_data_','_base','_steps','_chunks','_side','_apart','_late','_defs','_source','_lowered')) if p in n] or [99]
    order=sorted(names,key=lambda n:(kind(n),n)); T={}; done=set()
    while len(done)<len(names):
        for n in order:
            if n not in done and needs[n]<=done: T[n]=comp(f'{d}/{n}.lean'); done.add(n)
    rest=[n for n in order if n!=fin]; front=w1-c1
    print('%-24s whole %.1f s measured (front %.1f + lean %.1f) | split %d modules, sum %.1f s, measured here %.1f s, replayed with free cores: 4 jobs %.1f, 8 jobs %.1f, 64 jobs %.1f'%(e.split('.')[-2][:9]+'.'+e.split('.')[-1],w1,front,c1,len(names),sum(T.values()),w8,*[front+replay(rest,needs,T,n)+T[fin] for n in (4,8,64)]),flush=True)
