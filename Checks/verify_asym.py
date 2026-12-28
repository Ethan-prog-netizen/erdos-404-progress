"""Exact arithmetic checks independent of Lean. Python 3.10+."""
from fractions import Fraction as F
from math import prod

def reachable(p,indices,q):
    vals={0:()}
    for i in indices:
        x=prod(range(1-p,1-p+i))
        vals.update({(r+x)%q:s+(i,) for r,s in vals.items()})
    return vals

for p in (17,19):
    assert len(reachable(p,range(6,p),p*p))==p*p
    assert len(reachable(p,range(6),p))==p
    seeds=[b for b in range(1,p+1) if p-1 in reachable(b,range(1,b),p)]
    assert seeds==[2,*range(6,p+1)]
    allowed=[w for w in range(p*p) if w%p and all((w+i)%(p*p) for i in range(1,249))]
    assert len(allowed)==p*p-p-248+248//p
    assert max(sum((w+i)%(p*p)==0 for i in range(249,513)) for w in allowed)<=1
    assert max(sum((w+i)%(p*p)==0 for i in range(513,1025)) for w in allowed)<=2
    # Check the short-recursion exponents using every possible next size.
    ex=[F(0)]
    for k in range(1,513):
        c=next(i for i in range(6) if p**i>=k*k)
        ex.append(2*k if k<=32 else c+15+F(4*k,p)+max(ex[1:k//2+1]))
    margin=min(F(k)-F(k,16)-3-F(k,40)-ex[k] for k in range(249,513))
    assert margin>=0
    # Integer overhead polynomial P(a) for n=10+a.
    P=lambda a:16*(a+5)+(a+5)*(6*a+26)+a+4
    assert 7*P(0)<=3*512
    for a in (0,1,2):
        assert 2*P(a)-P(a+1)==6*a*a+61*a+135
    r=F(28,29)
    assert p*r**80>1
    error=r**249/(1-r)
    good=F(len(allowed),p*p)*(1-F(1,p)-F(2,p*p)/(1-F(2,p)))
    lower=F(len(seeds),p)*(good-error)
    assert lower > {17:F(9,100),19:F(27,125)}[p]
    print(p,'prefixes',len(seeds),'allowed',len(allowed),'margin',margin,
          'lower bound rounded down',int(lower*10**12)/10**12)
