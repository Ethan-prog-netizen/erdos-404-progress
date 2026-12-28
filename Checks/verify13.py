"""Exact arithmetic checks independent of Lean. Python 3.10+."""
from fractions import Fraction as F
from math import prod

def reachable(p,indices,q):
    vals={0:()}
    for i in indices:
        x=prod(range(1-p,1-p+i))
        vals.update({(r+x)%q:s+(i,) for r,s in vals.items()})
    return vals

from itertools import combinations
from math import factorial
p=13
B={0,3,5,9}
A=set(range(p))-B
assert len(reachable(p,A,p*p))==169 and len(reachable(p,B,p))==13
prefix=[b for b in range(1,p+1) if p-1 in reachable(b,range(1,b),p)]
assert prefix==[2,*range(5,14)]
allowed=[w for w in range(p*p) if w%p and all((w+i)%(p*p) for i in range(1,118))]
assert len(allowed)==48 and factorial(117*p)%p**127 and not factorial(117*p)%p**126
assert max(sum((w+i)%169==0 for i in range(118,513)) for w in allowed)<=3
assert 512<=4*169
def exponent(k,d=0):
    if k<=24 or d==4:return 2*k
    assert 4*k<=13**3
    return 19+F(k,12)+max(cached(m,d+1) for m in range(1,k//2+1))
from functools import cache
cached=cache(exponent)
margin=min(F(k)-F(k,12)-3-F(k,24)-cached(k) for k in range(126,513))
assert margin>=0
P=lambda a:16*(a+5)+(a+5)*(7*a+34)+a+4
assert 5*P(0)<=3*512
for a in (0,1,2):
    assert 2*P(a)-P(a+1)==7*a*a+72*a+161
r=F(19,20)
assert p*r**48>1
good=F(48,169)*(1-F(3,13)-F(4,169)/(1-F(2,13)))
lower=F(10,13)*(good-20*r**126)
assert lower>F(11,80)
print('p=13: prefixes',prefix,'seeds',len(allowed),'minimum exponent margin',margin,
      'lower bound rounded down',int(lower*10**12)/10**12)
tests=[(len(reachable(11,set(range(11))-set(b),121)),len(reachable(11,b,11)),b)
       for b in combinations(range(11),4)]
assert len(tests)==330
print('p=11: best dense coverage with full partner',max(t for t in tests if t[1]==11))
print('best dense coverage overall',max(tests))
assert max(t[0] for t in tests if t[1]==11)<121
for n,expected in [(3,112),(2,121)]:
    options=[(len(reachable(11,set(range(11))-set(b),121)),len(reachable(11,b,11)),b)
             for b in combinations(range(11),n)]
    assert max(options)[0]==expected
    print('p=11: partner size',n,'best pair and positions',max(options))
