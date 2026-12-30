import sys
sys.path.insert(0,'../AuditC')
from small import *
for i in range(6):
 d,q=groups(9+81*i,18)
 c=Counter((u-v)%q for L in d.values() for u in L for v in L)
 r=np.fft.fft([c[j] for j in range(q)]).real/2**18
 h=np.mean(r**3)
 g=np.fft.ifft(r**2).real
 costs=[sum(g[(u-v)%q] for v in L)*2-g[0] for L in d.values() for u in L]
 print(i,h,np.mean(r**2),np.percentile(costs,[50,98,100]),np.mean(sorted(costs)[-6000:]))
