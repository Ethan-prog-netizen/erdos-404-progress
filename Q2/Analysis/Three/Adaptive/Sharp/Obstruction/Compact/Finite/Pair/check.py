from fractions import Fraction as F
from itertools import product
from random import Random
s=F('.2551');a=F('.19');gamma=F('.70')
# b/k for recursive steps
b=F('2.1e-8')
assert ((5*s-gamma)*F('.00048')-15*b)>F('.0002')
assert (gamma+5*a)*F('.005')+600*F('1.01e-10')<F('.009')
assert F('.0049')-F('.00052')>F('.0043')
assert F('.0049')>100*b
assert F('.00048')<F('.0005')-2*b<F('.0005')+2*b<F('.00052')
assert ((gamma+3*F('.254'))/2*F('.9949')-5*a*F('.0051')-500*b-F('.02'))>F('.702')
assert F('.69')+F('.3178')-1-162*F('1.01e-10')>6*F('.0012')
print('All rate checks passed')
# Verify the grouping inequality on small signed arrays
for x in product(range(-2,3),repeat=6):
 groups=[sum(x[j:j+2]) for j in range(0,6,2)]
 cross=sum(u**4*v**2 for i,u in enumerate(x) for j,v in enumerate(x) if i//2!=j//2)
 assert sum(x)**6<=128*(sum(g**6 for g in groups)+6**4*cross)
print('Grouped sixth-power test passed')
# Independent checks of the affine displacement and smoothed correlation.
rng=Random(404)
for J,h,t in [(2,5,0),(3,6,1),(4,7,2)]:
 H=3**h;M=3**J;step=3**(h-J+t)
 for _ in range(10):
  # D and F with D'/D of valuation >= -1
  d0=M*rng.choice([1,2,4,5]);d1=M//3*rng.randrange(10)
  f0=M*rng.randrange(20);f1=3**t*rng.choice([1,2,4,5])
  def shift(x):
   return ((f0+f1*x+x*x)//M)*pow((d0+d1*x+2*x*x)//M,-1,H)%H
  shifts=[shift(H*i) for i in range(3**(J-t))]
  assert sorted(shifts)==list(range(shift(0)%step,H,step))
  g=[rng.randrange(-3,4) for _ in range(H)]
  B=[sum(v*v for v in g[j::step]) for j in range(step)]
  lhs=sum(v**4*sum(g[(i+d)%H]**2 for d in shifts) for i,v in enumerate(g))
  rhs=sum(v**4*B[(i+shift(0))%step] for i,v in enumerate(g))
  assert lhs==rhs
print('Thirty finite translation and projection examples passed')
from collections import Counter
for pattern in [(5,1,0),(4,2,0),(4,1,1),(3,3,0),(3,2,1),(2,2,2)]:
 slopes=sum(([j]*c for j,c in enumerate(pattern)),[])
 values=Counter()
 for digits in product(range(3),repeat=5):
  total=0
  for u,v in product(range(3),repeat=2):
   w=1
   for x,y in zip(slopes,(0,)+digits):w*=2 if (x*u+y-v)%3==0 else -1
   total+=w
  values[F(total,9)]+=1
 print(pattern,'W counts:',sorted((str(x),n) for x,n in values.items()))
 assert sum(x*n for x,n in values.items())==0
assert F('.9951')*(1-F('.00048'))<F('.9949')
