"""Check tag multiplicities by reduction in the triangular lattice and
common-position counts by ternary enumeration with different loop order."""
from collections import Counter
from itertools import combinations
from math import prod
from pathlib import Path
def powers(p,x,n):
    f,g=1,0
    a=[]
    for j in range(p*n):
        a.append((f,g))
        f,g=(x+j+1)*f,(x+j+1)*g+f
    return a,f,g
def tags(p,x,n,t):
    a,f,g=powers(p,x,n)
    m=p**t
    if f%(m*p)==0: u,v,w=p*m,0,p**(n-1)
    else: u,v,w=m,(g*pow(f//m,-1,m))%m,m
    assert f%u==0 and (g-f//u*v)%w==0 and f%w==0
    def red(b,c):return b%u,(c-b//u*v)%w
    R={(0,0)}
    for i,j in reversed(a):
        R |= {red(b+i,c+j) for b,c in R}
    assert len({b%p for b,c in R})==p
    return len(R)
def score(p,x,n,t):
    a,_,_=powers(p,x,n)
    m=p**t
    ans=0
    # binary mask for U. enumerate all subset sums
    for mask in range(1<<len(a)):
        b=[v%m for i,(v,_) in enumerate(a) if mask>>i&1]
        s=[0]
        for v in b:s.extend([(u+v)%m for u in s])
        ans+=max(Counter(s).values())<<(len(a)-len(b))
    return ans
if __name__=='__main__':
    q=[tags(5,25*z,2,2)*tags(5,25*z+10,3,4) for z in range(625)]
    print('q',Counter(q),flush=True)
    assert prod(q)**4 > 5**(625*4*98//10) # 1.568*6.25=9.8
    masks=[score(5,0,2,2)]+[score(5,25*z+10,3,4) for z in range(25)]
    assert masks==list(map(int,Path('Five/masks.txt').read_text().split()))
    assert (masks[0]**25*prod(masks[1:]))**40<5**(719*25)
    print('All five-adic checks passed.')
