from fractions import Fraction as F
from math import prod
assert __debug__
rows=[list(map(int,x.split())) for x in open('bridges')]
assert [a[0] for a in rows]==list(range(729))
a=[r[1] for r in rows]
assert a==[int(x.split()[1]) for x in open('table')]
assert all(3**54<=r[2]<=a[i]*a[(i+1)%729] for i,r in enumerate(rows))
m=F(sum(r[2] for r in rows),729)
s=F('.2551')
g=F('.4779')
e=(2+2*s-g)*27
assert m.numerator**e.denominator < m.denominator**e.denominator*3**e.numerator
print('Mean paired cost',m)
lam=F('1.2866')
assert min(s*lam,1-(1-g)*lam)>F('.3282')+F('10001e-10')
rho=F('.67195')
assert 42**10000<3**34022
assert F(34022,10000)*10/3+F('.00008')<(3*s-rho)*F('121.5')
assert (6+rho)*23+30+40<230
assert (5*s-rho)*47-15>12
assert rho*103+5*F('.19')*103+500+F(230,3)<750
assert (6+rho)*310<3000
assert F('.67190')+F('.3282')>1+6*F('.000015')+F('162e-10')
print('Collision, energy budget, induction and transfer passed')
import lower
