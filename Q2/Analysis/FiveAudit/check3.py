from collections import Counter
from math import prod,log
from fractions import Fraction as F
from independent import powers
def enumerate_tags(x,n,t,r):
    words,a,b=powers(3,x,n)
    assert a%3**t==0 and b%3**r==0
    m=3**t
    if a%(3*m):
        d=b*pow(a//m,-1,m)%m
        u,v=m,m
    else:
        u,v=3*m,3**r
        d=0
    pairs={(0,0)}
    for i,j in words:
        pairs|={((x+i)%u,(y+j-(x+i)//u*d)%v) for x,y in pairs}
    counts=Counter(x%m for x,y in pairs)
    return len(pairs),sum(c*c for c in counts.values()),max(counts.values())
six=[tuple(map(int,line.split())) for line in open('aligned.txt')]
assert [x[0] for x in six]==list(range(2187))
for z,q,v,m in six:
    assert 2800*m<=q
    if z in [0,1,2,9,67,125,391,887,1234,2186]:
        assert (q,v,m)==enumerate_tags(27*z,6,8,6)
three=[enumerate_tags(27*z+18,3,5,2) for z in range(243)]
assert all(q==384 and 64*m<=q for q,v,m in three)
# Each batch of 81 sorted counts is bounded below by its first entry.
P=prod(sorted(q*384 for z,q,v,m in six)[::81])
# sigma>0.2145 iff mean log exceeds 1.2145 * 27/2 = 65583/4000
assert P**4000>3**(27*65583)
assert (2800*64)**400>3**(815*27//5) # .815 * 13.5 * 400
s,v,c,alpha=map(lambda i:F(i,10000),[2145,6154,12300,1850])
h=1-v
assert 0<h<c-v<v
for i in [h,v]:
    m=s*i-alpha*(v-i)
    e=(2*(i-h)-i/2-m/2-s*i,i-h-3*m/4-s*i)
    print('endpoint',i,'penalties',e)
    assert max(e)<0
assert s*c>F(263,1000)
print('six rows',len(six),'triple cases',len(three),'energy exponent lower estimate',log(P,3)/27/13.5-1)
print('witness exponent',float(s*c),'linearization margin',2*v-c)
assert 2**19<3**12
assert 2**7*17**10>27**10 and F(25,361)<F(14,19)*F(11,95)
