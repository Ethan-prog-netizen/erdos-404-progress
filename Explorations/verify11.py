"""Exact finite checks for the 11-adic proof. Run with Python 3.10 or later."""
from fractions import Fraction as F
from math import prod, isqrt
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
def upper_root(num,den):
    scale=10**12
    u=isqrt(num*scale**2//den)+1
    assert u*u*den>=num*scale**2
    return F(u,scale)
def bound(a,k,N):
    K=k
    cost=0
    while k>7:
        j=L=0
        while True:
            i=a+j+1
            t=1+(i%11==0)+(i%121==0)
            if L+t>k//2+3:break
            L+=t
            j+=1
        r=L-3
        assert 0<=2*r<=k and k-1-r>=3 and j<=L<k
        cost+=6+2*(L-j)
        a+=j
        k-=L
    # Only one 3-jump in the terminal segment. Distinct values mod 121 there.
    assert 3<=k<=7 and (a+k-2)%121==0
    cost+=k+1
    return upper_root(11**cost,3**N)
# Long estimate: log_11(3)>=5/11, exponent margin >= k/20
assert 3**11>=11**5
# k*(50/121-2/11-1/20) >= H(n)
def H(n):
    b=n-6
    return 2*b*(n-3)+2*(2*b+1)+(2+F(50,121))*(b-1)
assert 512*(F(28,121)-F(1,20))>=H(10)
# Quadratic gap has nonnegative finite differences
D=[2*H(i)-H(i+1) for i in (10,11,12)]
assert D[0]>0 and D[1]>D[0] and D[2]-2*D[1]+D[0]>0
assert 11*F(19,20)**40>=1
tail=20*F(19,20)**513
quota=1-F(4,11)-F(5,121)/(1-F(2,11))
total=F(0)
for a in range(1,33):
    if a%11==0:continue
    assert sum((a+i)%121==0 for i in range(1,513))==4
    V=0
    losses=[]
    for N in range(1,513):
        t=1+((a+N)%11==0)+((a+N)%121==0)
        V+=t
        if t==3 and V<=512:losses.append(bound(a,V,N))
    keep=quota-sum(losses)-tail
    if keep>0:
        print(a,len(losses),float(sum(losses)),float(keep))
        total+=keep
lower=F(len(starts),11)*total/121
print('lower rounded down',int(lower*10**12)/10**12)
assert lower>F(117,2000)
# Explicit enumeration of the classes modulo 11^3 on the short range.
for a in range(1,33):
    if a%11==0:continue
    good=0
    for x in range(a,1331,121):
        if any((x+i)%1331==0 for i in range(1,513)):continue
        good+=1
        v=0
        for i in range(1,513):
            z=x+i
            v+=1
            while z%11==0:
                z//=11
                v+=1
            assert v==i+(a+i)//11-a//11+(a+i)//121
    assert good==7
print('All exact checks passed.')
