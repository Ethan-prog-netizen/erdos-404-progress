from fractions import Fraction as F
from math import prod
def P(x,i):return prod(range(x+1,x+i+1))
def codes(mask,q):
    z={0:()}
    for i in range(7):
        if (mask>>i)&1:
            z.update({(a+P(-7,i))%q:s+(i,) for a,s in z.items()})
    return z
A=codes(47,49)
B=codes(80,7)
assert (len(A),len(B))==(29,4)
assert max(len(codes(i,49)) for i in range(127))==47
assert max(len(codes(i,49))*len(codes(127-i,7)) for i in range(128))==116
print('A,B sizes 29,4. Largest proper coverage 47. Largest split product 116.')
for a in A.values():
    for b in B.values():
        vals=set()
        for u in range(343):
            x=7*u-11
            y=1+P(x,2)+P(x,11)*sum(P(7*u,i) for i in a+b)
            assert y%7==0
            vals.add(y//7%343)
            if y%49==0:assert u%7==4 and P(x,11)%343 in range(49,343,49)
        assert len(vals)==343
print('116 one-row permutations modulo 343 checked.')
for i in range(1,10001):
    n=max(1,(i-1).bit_length())
    v=0
    for j in range(min(i,n+2)):
        if j:
            v+=1
            h=i-j
            while h%7==0:v+=1;h//=7
        assert 1+v<2*n+5
assert F(1,3)+F(1,8)==F(11,24)
assert 116**5>7**12 and F(100,99)**125<7
assert F(99,100)**100<F(1,2) and 16*100<=41000 and 700*24<2**16
assert 175*37*16+450*37+150<=3*41000
for n in range(17,1025):
    b=2*n+5
    assert 175*b*n+450*b+150<=3*2**(n-1)
print('Jump bounds through 10000, overhead for n=16..1024, exact geometric and exponential constants checked.')
