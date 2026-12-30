from fractions import Fraction as F
from math import prod
rows=[list(map(int,x.split())) for x in open('table')]
assert [r[0] for r in rows]==list(range(6561))
assert all(w==384 and q>=192000*b*c for z,q,w,b,c in rows)
q=sorted(r[1] for r in rows)
Q=prod(q[::9])
s=F(4760,19683)
assert Q**2>3**24443 and 729*27*(1+s)==24443
a=F('.19')
assert 192000**200>3**2187
assert (s-a-F('.0001'))/4>F(1,5000)
print('Group and peak bounds passed',float(s))
v=F('.63750045'); c=F('1.2750004'); h=1-v
b=F('.0000004');m=F('.0001')
assert 2*v>c+b and v+m<1 and F('.65')-v>m
for i in [h,v]:
 M=s*i-a*(v-i)
 margins=[s*i-r for r in [2*(i-h)-(i+M)/2,i-h-9*M/10,i-h-7*M/10-i/20]]
 print('Squared margins',*[float(t) for t in margins])
 assert min(margins)>F('.00000144')
assert (F('.00000144')-(1+s)*b)/2-b>F('.00000007')
assert s*m/2>F('.00001')
assert (s*(F('.65')-v)-b)/2-b>F('.001')
d=F('.0000002')
assert s*d/2>F('.00000002')
assert s*c-d>F('.30833')
print('Pointwise, TV and witness margins passed',float(s*c-d))
