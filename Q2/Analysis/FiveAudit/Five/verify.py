from math import prod,log,exp
from pathlib import Path
rows=[tuple(map(int,line.split())) for line in Path('counts.txt').read_text().splitlines()]
assert sorted(z for z,q in rows)==list(range(3125))
Q=prod(q for z,q in rows)
a,*b=map(int,Path('masks.txt').read_text().split())
assert len(b)==25
Z=a**25*prod(b)
assert Z<3633000000000**25
assert Q>12590000**3125
# Qold^2/Zmean > 5^(.260 * 25/4) follows from s=.568
# (2*1.568-.260)*25/4 = 17.975
assert 5**719>3633000000000**40
# rho = 1.305
from fractions import Fraction as F
def test(s,g,rho):
    d=s-(1-s)*rho
    e=s*rho-(1-g)
    print('diagonal and off-diagonal margins:',d,e)
    assert min(d,e)>0
test(F(568,1000),F(260,1000),F(1305,1000))
# Optional 25-index tags, s=.6252 and g=.3753
assert 12590000**1600>5**16252
assert (12590000**2)**1600>3633000000000**1600*5**3753
test(F(6252,10000),F(3753,10000),F(1))
print('25-index geometric mean',exp(sum(log(q) for z,q in rows)/len(rows)))
print('mask geometric mean',exp(log(Z)/25))
