"""Exact rational checks for the prescribed-target separation argument."""
from fractions import Fraction as F
from math import prod
from pathlib import Path
items=[list(map(int,l.split())) for l in Path("Previous/probe.txt").read_text().splitlines()]
assert [z for z,q,w,m in items]==list(range(19683))
counts=sorted(360*q for z,q,w,m in items)
# Each batch of 729 is bounded below by its first value and above by its last.
lo=prod(counts[::729]); hi=prod(counts[728::729])
# 27*27/2 times 1.21862; 27*27/2 times 1.219
# Compare log(x) to e log(3) using a rational atanh series with a geometric tail.
def log_bounds(a):
    z=(F(a)-1)/(F(a)+1)
    assert 0<=z<=F(1,2)
    low=sum(2*z**(2*j+1)/(2*j+1) for j in range(16))
    return low,low+2*z**33/(33*(1-z*z))
for n,x,sign in [(121862,lo,1),(121900,hi,-1)]:
    e=F(729*n,200000)
    k=x.bit_length()-1
    low,high=log_bounds(F(x,2**k))
    low+=k*log_bounds(2)[0]
    high+=k*log_bounds(2)[1]
    assert (low>e*log_bounds(3)[1] if sign==1 else high<e*log_bounds(3)[0])
s,S=F(21862,100000),F(219,1000)
v,c,t,b=map(lambda x:F(x,1000000),(630501,1261000,455000,454000))
h=1-v
assert 0<h<c-v<v
for i in [h,v]:
    m=s*i-F(17,100)*(v-i)
    margins=[s*i-z for z in (2*(i-h)-(i+m)/2,i-h-9*m/10,i-h-7*m/10-i/20)]
    assert min(margins)>0
    print('normalized conductor',i,'minimum slope margin',min(margins))
assert t>b and 2*b<1
gap=min(h,t+b-v)-2*S*v
assert gap>0
print('long-tail margin',gap,'short-tail margin',min(t-b,1-2*b))
for name,u,rate in [('prefix',v,1378),('suffix',c-v,1378),('total',c,2756)]:
    assert s*u>F(rate,10000)
    print(name,'witness exponent at least',s*u)
print('linearization slack',2*v-c)
