from fractions import Fraction as F
from collections import Counter
from pathlib import Path
from math import prod

data=[list(map(int,r.split())) for r in Path('probe.txt').read_text().splitlines()]
assert [r[0] for r in data]==list(range(19683))
assert all(q>=195072 and 5152*m<=q for z,q,w,m in data)

def triple(z):
    a,b=1,0
    pairs=[(0,0)]
    for i in range(1,10):
        pairs += [(x+a,y+b) for x,y in pairs]
        a,b=a*(27*z+i),a+b*(27*z+i)
    assert a%81==0 and a%243!=0 and b%9==0
    d=b*pow(a//81,-1,81)%81
    tags={(x%81,(y-d*(x//81))%81) for x,y in pairs}
    assert len(tags)==360 and max(Counter(x for x,y in tags).values())<=7
    assert len({x%3 for x,y in tags})==3
for z in range(27): triple(z)
# s = .218, alpha = .170
assert (360*195072)**1000 > 3**16443
assert (51*5152)**200 > 3**2241
s,v,c,alpha=map(lambda z:F(z,10000),(2180,6302,12600,1700))
h=1-v
assert 0<h<c-v<v and (s-alpha-F(1,10000))/4>F(1,5000)
for i in (h,v):
    m=s*i-alpha*(v-i)
    assert m>0
    bounds=[2*(i-h)-(i+m)/2, i-h-9*m/10, i-h-7*m/10-i/20]
    margins=[s*i-z for z in bounds]
    print('i =',i,'margins',margins)
    assert min(margins)>0
assert s*c>F(274,1000)
print('Witness exponent',s*c,'linearization slack',2*v-c)
assert 2**7*17**10>27**10 and 2**19<3**12
assert F(5,19)**2<(1-F(5,19))*(1-F(84,95))
print('Triple and six-row bounds, slope margins and obstruction checks passed.')
