"""Exact margin tests and finite checks of the modular counting argument."""
from fractions import Fraction as F
from collections import Counter
from math import gcd,isqrt
for p,s,v,c,alpha in [(3,187,596,1190,400),(5,568,821,1640,280)]:
    s,v,c,alpha=[F(x,1000) for x in (s,v,c,alpha)]
    h=1-v
    assert 2*v>c and 0<h<c-v
    def penalties(i):
        m=s*i-alpha*(v-i)
        if p==5:
            return (i-2*h-s*i,i-h-m/2-s*i)
        return (2*(i-h)-i/2-m/2-s*i,i-h-3*m/4-s*i)
    worst=max(max(penalties(i)) for i in (h,v))
    assert worst<0
    assert 22**10>3**27
    assert 1710**16>5**72
    assert s*c>(F(222,1000) if p==3 else F(931,1000))
    print('prime',p,'conservative slope margin',-worst,'linearization margin',2*v-c,'witness exponent',s*c)

def conv(a,b,q):
    z=Counter()
    for i,u in a.items():
        for j,v in b.items(): z[i*j%q]+=u*v
    return z

def energy(a): return sum(u*u for u in a.values())
for p,high in [(3,5),(5,4)]:
    for d in range(1,high+1):
        q=p**d
        G=[i for i in range(1,q) if i%p]
        lam={}
        for t in G:
            lam[t]=min(max(a,min(t*a%q,(-t*a)%q)) for a in range(1,isqrt(q)+2))
        for T in range(1,max(lam.values())+1):
            assert sum(x<=T for x in lam.values())<=8*T*T
        for X in sorted({1,isqrt(q),q//3,q,2*q}):
            I=Counter(i%q for i in range(-X,X+1) if i%p)
            for t in G:
                n=sum(u*I[t*i%q] for i,u in I.items())
                assert n<=16*(F(X*X,q)+F(X,lam[t]))
            mu=Counter({i:(i%7)+1 for i in G[::3]})
            assert energy(conv(mu,I,q))**2<=energy(mu)*energy(conv(mu,conv(I,I,q),q))
        print('finite lattice and convolution checks',q,'passed')
