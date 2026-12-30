from fractions import Fraction as F
from math import prod
assert __debug__
def load(file):
    a={}
    for line in open(file):
        x,n,e,z,h=map(int,line.split())
        assert (x,n,e,z) not in a and h>0
        a[x,n,e,z]=h
    return a
counts=load('data')
peaks=load('peaks')
used=set()
# log upper rounded upwards in 1/10000 units, certified by integer powers
def log_upper(num,den):
    import math
    b=round(math.log(num/den,3)*10000)+1
    assert b>0 and num**10000 < 3**b*den**10000
    return F(b,10000)
# Instead of 1710 large exponentiations, take a product by alignment
def avg_bound(rows):
    import math
    # rational upper via grouping, then exact powers using low denominators
    h=prod(rows)
    n=len(rows)
    v=math.ceil(math.log(h,3)*100)
    assert h**100<=3**v
    return F(v,100*n)
tot=F(1)
for x in range(27,244,27):
    e=11 if x==216 else 10 if x%81==54 else 9
    block=0
    for y,n,a in [(x,9,4),(x+9,18,e)]:
        keys=[(y,n,a,z) for z in range(3**max(0,a-5))]
        used.update(keys)
        peak=max(peaks[k] for k in keys)
        assert peak<=(3 if n==9 else 4)
        if n==9:
            block+=log_upper(counts[keys[0]],1)+2*a
        else:
            block+=avg_bound([counts[k] for k in keys])+2*a
    tot+=block
assert used==set(counts)==set(peaks)
print(len(used),'environments. Upper mean log of unnormalized factors q^2 H per cycle',float(tot))
assert 2**1000000>3**630929
l=F(630929,1000000)
rho=F('.28285')
rate=(6*243*l-F('364.5')-tot)/F('121.5')
print('Certified unrestricted decay rate above',float(rate))
assert rate>rho
P=2**27
A=P-2*(384*2**18-99444000)
B=A-3312000
Q=A*(A*A*B-10*P*P*A//64)**2*(A*97788000-P*P//64)
assert Q**5000>3**762483
assert (tot-3*F('152.4966'))/(F(10,3)-F(2,3**14))<F('19.07')
assert 1300000000**1000>3**19070
print('Original G below 1.3 billion')
assert 12**1000<3**2268
assert (5*F('.0938')-rho)*1997-5*35>100
assert 5*2003+rho*2003+F(300,3)<12000
assert (6+rho)*5000<100000
s=F('.2551');alpha=F('.19');v=F('.683955');h=1-v;c=F('1.3679')
assert 2*v>c and c-v>F('.0001')
for t in [h,v]:
    m=s*t-alpha*(v-t)
    assert 0<m<t/3
    assert rho*t-(2*(t-h)-t)>F('.00002')
    assert rho*t-(t-h-m)>F('.00002')
assert s*v+(2*l-1)*(c-v)>F('.35356')
print('Induction, affine sampling, density and witness-count checks passed')
