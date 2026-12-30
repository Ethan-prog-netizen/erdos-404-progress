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
assert __debug__
from pathlib import Path
from math import prod
W[()]=0
for h,w in W.items():
    if not h: continue
    # Multiplicities of the labels used in the chosen triple
    e={1:[3],2:[1,2],3:[1,1,1]}[len(h)]
    permutations={1:1,2:3,3:6}[len(h)]
    if len(h)==2 and h[0]==h[1]:
        assert F(w,100)**3<=24*h[0]**6
    else:
        assert F(w,100)**3 <= 27*permutations*prod(F(t*t,k)**k for t,k in zip(h,e))
    for j in range(len(h)):
        s=list(h)
        s[j]-=1
        assert w-W[tuple(sorted(filter(bool,s)))]<=508
lo=min(w for w,t in a)
hi=max(t for w,t in a)
print('243 environments, minimum cost in cents',lo,'maximum excess in cents',hi)
assert lo>=99224 and hi<=80683
assert 8+2*F(hi,100)<1622
path=Path(__file__).resolve().parent/'Compact/Finite/Pair/Signed/Long'
def rows(name):
    return [list(map(int,l.split())) for l in (path/name).read_text().splitlines()]
assert rows('Overlap/guards')==[[z,4096*(z%3),128*(z%3)] for z in range(729) if z%3!=2]
assert rows('guard2.txt')==[[z,36864,128] for z in range(2187) if z%9 in (2,5)]
P=2**27
A=P-2*(384*2**18-99444000)
B=P-2*(384*2**18-97788000)
C=97788000
T=A*C-P**2//64
h=F(19379,10000)
assert h<=F(lo,51200)
def test(name,b,goal):
    assert 6*b**3>goal
    print(name, 'lower bound',float(6*b**3),'>',goal)
for N,R,q,goal in [(A*(A*B-10*P**2//64),A*B,3**40,38),(A*T,T,3**41,37)]:
    test('81 positions',h-(F(508,100)-h)*F(R*(P-A),N)-F(1622*q,N),goal)
test('27 positions',F(3*P//2-3*(P-A)-8*3**13,A),15)
test('54 positions, j <= 2',1-F(2*3**30,T),5)
# Multiply all per-cycle log exponents by 3*729.
assert (38**6*37**2)**729*15**728*5**648>F(276,10)**7290
print('Geometric mean strictly above 27.6')
