from fractions import Fraction as F
from math import prod
rows=[list(map(int,x.split())) for x in open('table')]
assert [r[0] for r in rows]==list(range(2187))
assert all(w==344 and q>=249000*b*c for z,q,w,b,c in rows)
q=sorted(r[1] for r in rows)
# sorted batches give a lower mean log bound
Q=prod(q[::81])
# 27 batches; 1.23125 * 27/2 * 27
s=F('.23125');a=F('.17')
def above(base,exponent):
    return base**exponent.denominator > 3**exponent.numerator
assert above(Q,(1+s)*27*27/2)
assert above(249000,(1-a)*27/2)
print('Verified group rate and maximum atom bounds.')
v=F('.6341');h=1-v;c=F('1.268');b=F('.00004');m=F('.0001')
assert 2*v-c>b and v+m<1 and F('.65')-v>m
for i in [h,v]:
    M=s*i-a*(v-i)
    margins=[s*i-r for r in [2*(i-h)-(i+M)/2,i-h-9*M/10,i-h-7*M/10-i/20]]
    print('Minimum squared margin',i, min(margins))
    assert min(margins)>F('.00060')
    assert (min(margins)-(1+s)*b)/2-b>F('.0002')
assert s*m/2>F('.000011')
assert s*c-b>F('.293')
assert 12*s-2>s
assert 2*v-c-b>F('.00015')
print('Witness exponent',s*c-b,'tail coverage margin',12*s-2)
assert 10*s>2
assert (F('.00060')-(1+s)*11*b)/2>F('.00002')
assert F('.02')-s/2 < -F('.01')
assert h>0 and v<F('.65')<c-10*b
print("All path and terminal transfer margins verified.")
