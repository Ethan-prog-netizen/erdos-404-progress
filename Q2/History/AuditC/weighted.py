exec(open('check.py').read().split('def count')[0])
from itertools import product
W={(1,):100,(2,):400,(1,1):288,(1,2):686,(2,2):1153,(1,1,1):545,(1,1,2):865,(1,2,2):1373}
def profile(x):
    labels9,_=labels(x,9,243)
    groups=Counter(labels9)
    bins=[[] for _ in range(243)]
    for (v,c),t in groups.items():bins[v].append(t)
    assert sum(t==2 for t in groups.values())==128
    cost=extra=0
    for b in bins:
        if not b:continue
        cost+=W[tuple(sorted(b))]
        for s in product(*(range(t+1) for t in b)):
            h=tuple(sorted(t for t in s if t))
            if h:
                extra+=W[h]-100*sum(t*t for t in h)
    return cost,extra
a=[profile(18+81*k) for k in range(243)]
print(min(a),max(a),max(t for w,t in a),min(w for w,t in a)/51200)
P=2**27;A=P-2*(384*2**18-99444000);B=A-3312000;C=97788000
for N,R,q in [(A*(A*B-10*P**2//64),A*B,3**40),(A*(A*C-P**2//64),A*C-P**2//64,3**41)]:
 b=1.9379-(5.08-1.9379)*R*(P-A)/N-1622*q/N
 print(b,6*b**3)
print(6*((P*1.5-3*(P-A)-8*3**13)/A)**3)
print((27**6*27**2*14*5**(8/9))**.1)
