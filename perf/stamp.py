import sys,time
t0=p=time.time()
for l in sys.stdin:
    t=time.time(); sys.stdout.write('%8.1f %6.1f %s'%(t-t0,t-p,l)); sys.stdout.flush(); p=t
