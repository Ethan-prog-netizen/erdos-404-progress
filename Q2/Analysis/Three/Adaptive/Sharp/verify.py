from math import prod,log
from fractions import Fraction as F
data={}
for line in open('table'):
    n,start,x,q,c=map(int,line.split())
    key=(n,x,q)
    assert key not in data
    data[key]=c
def v3(n):
    return 0 if n%3 else 1+v3(n//3)
used=set()
def cost(x,n):
    e=sum(v3(x+i) for i in range(1,n+1))
    if (x+n)%27==0:e-=max(v3(x+n)-4,0)
    q=3**e
    k=n,x%q,q
    used.add(k)
    return data[k]
def best(x):
    return min(cost(x,12)*cost(x+12,15),cost(x,15)*cost(x+15,12),cost(x,9)*cost(x+9,9)*cost(x+18,9))
Z=prod(best(27*i) for i in range(729))
assert used==set(data)
g=2.5102-log(Z,3)/(729*13.5)
print(len(used),g,.2551/(1.2551-g))
assert __debug__
s=F('.2551')
g=F('.4666')
lam=F('1.268')
def greater(x,y):
    x=F(x)
    return x.numerator**y.denominator>3**y.numerator*x.denominator**y.denominator
m=F(sum(best(27*i) for i in range(729)),729)
e=(2+2*s-g)*27/2
assert m.numerator**e.denominator < m.denominator**e.denominator*3**e.numerator
assert min(s*lam,1-(1-g)*lam)>F('.3234')+F('10001e-10')
print('Arithmetic mean certificate',m,'collision savings',s*lam,1-(1-g)*lam)
rho=F('.6768')
budget=(3*s-rho)*F('121.5')
assert F(354,3**14)<F('.00008')
a=F('34.6')
assert a.numerator**10000 < a.denominator**10000*3**32258
assert F(32258,10000)*10/3+F('.00008')<budget
assert (6+rho)*23+30+40<230
assert (5*s-rho)*47-15>12
assert rho*103+5*F('.19')*103+500+F(230,3)<750
assert (6+rho)*310<3000
assert F('.6767')+F('.3234')>1+6*F('.000015')+F('162e-10')
print('Energy threshold, induction and transfer margins passed')
P=2**27
A=P-2*(384*2**18-99444000)
B=A-3312000
Q=A*(A*A*B-10*P*P*A//64)**2*(A*97788000-P*P//64)
# Use a slightly coarser rational exponent to avoid very large powers
s1=F(255116,1000000)
assert greater(Q,F("152.4966")) and F("152.4966")>(1+s1)*243/2
assert 1/(1-s1)>F('1.34249')
print('Linear range check passed')
