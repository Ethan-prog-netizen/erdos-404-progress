"""Exact finite checks for the 11-adic proof. Run with Python 3.10 or later."""
from fractions import Fraction as F
from math import prod
def sums(x, inds, q):
    S={0}
    for i in inds:
        z=prod(range(x+1,x+i+1))
        S |= {(s+z)%q for s in S}
    return S
assert len(sums(-11,range(9),121))==121
assert sums(-11,[9,10],11)=={0,1,10}
starts=[d for d in range(1,12) if 10 in sums(-d,range(1,d),11)]
assert starts==[2,*range(5,12)]
seeds=[i for i in range(1,29) if i%11]
assert len(seeds)==26
short=0
for a in seeds:
    def V(i):
        return i+(i+a)//11-a//11+(i+a)//121
    assert sum((i+a)%121==0 for i in range(1,513))==4
    assert all(V(i)==i+sum((a+j)%11==0 for j in range(1,i+1))+
               sum((a+j)%121==0 for j in range(1,i+1)) for i in range(1,513))
    for N in range(121-a,513,121):
        k=V(N)
        if k>512:continue
        short+=1
        assert V(N)-V(N-1)==3
        if a+N==121:
            assert k==133-a-a//11
            targets,cap=((64,95,110,118),46) if a<=10 else (
                ((69,98,111,119),42) if a<=21 else ((75,100,113,120),38))
            s,c=0,0
            for u in targets:
                t=u-a
                j,L=t-s,V(t)-V(s)
                r=L-2
                assert s<t<N and 0<=2*r<=k-V(s) and k-V(s)-1-r>=3
                assert max(V(i)-V(i-1) for i in range(s+1,t+1))<=2
                c+=4+2*(L-j)
                s=t
            assert c+2*(k-V(s))<=cap
            assert 11**cap*90**2<=3**N
        else:
            d,H,c,R=((5,8,90,214) if k<=256 else (5,9,92,232)
                     if a+N==242 else (6,8,124,335) if a+N==363 else (6,8,144,456))
            assert H>=7 and k<=H*2**d and N>=R
            assert 6*d+2*(V(N-1)-(N-1))+2*H<=c
            assert 11**c*15000**2<=3**R
def overhead(n):
    b=n-6
    return 3630*(2*b*(n-3)+2*(2*b+1))+8100*b
assert overhead(10)<=719*512
# The difference polynomial is quadratic, so nonnegative first and
# second forward differences here establish the induction for all n.
gap=[2*overhead(n)-overhead(n+1) for n in (10,11,12)]
assert gap[0]>0 and gap[1]>gap[0] and gap[2]-2*gap[1]+gap[0]>0
assert 3**11>=11**5 and F(30,29)**60<=11
quota=1-F(4,11)-F(5,121)/(1-F(2,11))
loss=F(1,90)+F(512,15000)+30*F(29,30)**513
lower=F(len(starts),11)*F(len(seeds),121)*(quota-loss)
assert lower>F(21,250) and lower/2>F(21,500)
print('seeds',seeds,'prefixes',starts,'active seed-level pairs',short)
print('Lower bound rounded down to 12 decimal places',int(lower*10**12)/10**12)
print('All comparisons passed with exact rational arithmetic.')
