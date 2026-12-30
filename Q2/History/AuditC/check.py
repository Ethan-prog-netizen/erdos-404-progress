from collections import Counter
from fractions import Fraction as F
def labels(x,n,q):
    f,g=1,0
    masks=[(0,0)]
    for j in range(1,n+1):
        masks += [(s+f,t+g) for s,t in masks]
        f,g=f*(x+j),g*(x+j)+f
    assert f%q==0
    c=g*pow(f//q,-1,q)%q
    return [(s%q,(t-(s//q)*c)%q) for s,t in masks],f
def count(x):
    left,f=labels(x,9,81)
    right,_=labels(x+9,9,243)
    assert Counter(Counter(right).values())=={1:256,2:128}
    l=Counter()
    for mask in range(512):
        s=0
        for j in reversed(range(9)):
            s=(mask>>j&1)+(x+j+1)*s
        l[s%19683]+=1
    m=[0]*19683
    p=[0]*19683
    for (v,c),num in Counter(right).items():
        shift=f*v%19683
        for a,t in l.items():
            i=(a+shift)%19683
            m[i]+=t*num
            p[i]+=t*(num//2)
    assert sum(m)==2**18 and sum(p)==2**16
    return [sum(max(0,a-(r+1)*b) for a,b in zip(m,p)) for r in range(3,8)]
data=[count(9+81*k) for k in range(243)]
print([max(a)/2**18 for a in zip(*data)])
