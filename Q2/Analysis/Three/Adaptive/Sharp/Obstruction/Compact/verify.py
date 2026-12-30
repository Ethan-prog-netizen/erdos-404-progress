from fractions import Fraction as F
from itertools import product
from collections import Counter,defaultdict
from math import prod
from random import Random
from pathlib import Path
s=F('.2551');alpha=F('.19');gamma=F('.683');rate=F('.684')
assert F('.0003')*(gamma+5*alpha)+600*F('1.01e-10')<F('.0005')
assert (5*s-gamma)*47-15>12
assert 97-53-1>20
assert 6*23+rate*23+30<190
assert (rate-gamma)*2999990/3 > ((2*gamma+rate)/3*103+5*alpha*103+500+F(190,3)+200)
assert F('.6824')+F('.3178')-1-162*F('1.01e-10')>6*F('.000025')
assert F('.000025')>F('1e-11')
print('Revised induction, terminal and transfer margins passed')
p=Path('Finite/Pair/Signed/Long/Overlap/guards')
g=[list(map(int,r.split())) for r in p.read_text().splitlines()]
assert [z for z,n,m in g if n==0]==list(range(0,729,3))
print('All 243 separating guard environments have zero deletions')
def val(x):
 t=0
 while x%3==0:x//=3;t+=1
 return t
for j in range(14):
 for u in [1,2,4,5,7,8]:
  z=3**j*u-1
  for phase,n,I in [(0,27,13),(1,81,40),(4,81,40),(7,54,28+j),(7,81,41+j)]:
   f=[val(243*z+27*phase+i) for i in range(1,n+1)]
   assert sum(f)==I
   if n==81 and phase==7 and j:continue
   assert I<=41 and I>=2*max(f)
print('Valuations and periods passed')
assert 3**36==150094635296999121
print('Index period',3**36,'reduction factor',3**87)
# Small independent examples of the revised weighted Fourier estimate
def tags(X,n):
 a=[(0,0)];f=1;h=0
 for i in range(n):
  a+=[(x+f,y+h) for x,y in a]
  f,h=f*(X+i+1),f+h*(X+i+1)
 q=3**val(f);C=h*pow(f//q,-1,q)%q
 d=defaultdict(list)
 for x,y in a:d[x%q].append((y-C*(x//q))%q)
 return q,d
def triple(c,q,weights):
 out=Counter()
 for ijk in product(range(len(c)),repeat=3):
  out[sum(c[i] for i in ijk)%q]+=prod(weights[i] for i in ijk)
 return out
rng=Random(404)
nchecks=0
for z in range(12):
 q,d=tags(9*z,9)
 for c in d.values():
  if len(c)<2:continue
  v=[rng.randint(-4,5) for _ in c]
  w=[F(rng.randint(1,5)) for _ in c]
  C=max(triple(c,q,[1/x for x in w]).values())
  lhs=sum(x*x for x in triple(c,q,v).values())
  assert lhs<=C*sum(x*y*y for x,y in zip(w,v))**3
  nchecks+=1
print('Weighted checks on actual small factorial fibres',nchecks)
P=2**27
A=P-2*(384*2**18-99444000)
B=P-2*(384*2**18-97788000)
C=97788000
Q=A*(A*B*A-10*P**2//64*A)**2*(A*C-P**2//64)
target=(3*s-rate)*F('121.5')
power=(1+s)*F('121.5')
assert Q**power.denominator>3**power.numerator
assert F(354,3**14)<F('.00008')
assert F('9.8778')+F('.00008')<target
assert F('25.93')**10000<3**29633
assert F(29633,10000)*F(10,3)<F('9.8778')
print('Sufficient geometric mean 25.93 passed the exact budget comparison')
assert 2*2<5<23-2
