from fractions import Fraction as F
from itertools import product
from collections import Counter
from math import prod
s=F('.2551')
gamma=F('.72')
b=F('1e-10') # limit of b/r
assert 3*s-gamma>F('.045')
assert (3*s-gamma)*F('.0049')>105000*b
assert 5*s*F('.0048')-F('.95')*F('.0003')>gamma*F('.0051')+105000*b
assert (gamma+5*F('.19'))*F('.011')+1000*b<F('.019')
assert gamma-F('.019')>F('.700')
assert (F('.699')-1+F('.3178'))/6>F('.0027')
assert F('.0027')>F('1e-11')
assert F('.0048')<F('.005')*F('.99')<F('.0051')<F('.011')/2
assert 10*F('.0049')>3*F('.005')
assert 2*F('.0051')<F('.011')
print("Moment induction and transfer margins passed.")
# Mobius sum on partitions of six labels
def parts(n):
 if n==0:
  yield []
  return
 for p in parts(n-1):
  yield p+[[n-1]]
  for i in range(len(p)):
   yield p[:i]+[p[i]+[n-1]]+p[i+1:]
from math import factorial
coef=Counter()
for p in parts(6):
 coef[sum(len(c)==1 for c in p)]+=prod(factorial(len(c)-1) for c in p)
assert sum(coef.values())==720 and coef[6]==1 and coef[5]==0
assert F(719,40**2)<F(1,2)
print('Unsigned partition coefficients by number of singletons',sorted(coef.items()))
def delta(x):return 2 if x%3==0 else -1
signs=[e for e in product([-1,1],repeat=6) if sum(e)%3==0]
assert len(signs)==22
for n0 in range(7):
 for n1 in range(7-n0):
  n2=6-n0-n1
  a=(0,)*n0+(1,)*n1+(2,)*n2
  allowed=[e for e in signs if sum(x*y for x,y in zip(a,e))%3==0]
  if 5 in (n0,n1,n2):assert not allowed
  for t in product(range(3),repeat=5):
   t=(0,)+t
   direct=sum(prod(delta(x+y*u-v) for x,y in zip(t,a)) for u in range(3) for v in range(3))
   fft=sum(delta(sum(x*y for x,y in zip(t,e))) for e in allowed)
   assert 2*direct==9*fft
print("Ternary identity passed for all slope multiplicities and normalized digits.")
