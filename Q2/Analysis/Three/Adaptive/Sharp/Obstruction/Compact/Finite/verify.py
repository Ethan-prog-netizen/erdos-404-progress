from fractions import Fraction as F
from itertools import product
from collections import Counter,defaultdict
from math import prod
# Lower bound obstruction for 27 positions, upward rounded savings
bounds=[10539,7663,5004,2828,1405,699,416,314]
for j,a in enumerate(bounds):
 n=F(2**27,3**(13+j))
 assert ((n+2)**3/6)**1000 < 3**a
limit=(sum(F(2*a,1000*3**(j+1)) for j,a in enumerate(bounds))+F(bounds[-1],1000*3**len(bounds)))/F('13.5')
assert limit<F('.6803')
print('27-index universal upper rate',limit,float(limit))
s=F('.2551');alpha=F('.19');gamma=F('.69')
assert 5*s*497-15-gamma*503>250
assert 2997-503-1>1000
assert F('0.002')*(gamma+5*alpha)+600*F('1.01e-10')<F('.0034')
assert (F('.686')+F('.3178')-1-162*F('1.01e-10'))/6>F('.0006')
assert F('.70')*1081+6*1081+5*2+3<8000
# In units of b, k >= 19 million b
assert ((2*gamma+F('.70'))/3-gamma)*19000000 > (2*gamma+F('.70'))/3*3003+5*alpha*3003+500+F(8000,3)+40000
print('Induction margins passed')
def triple_energy(a,q):
 c=Counter((x+y+z)%q for x,y,z in product(a,repeat=3))
 return sum(t*t for t in c.values())
def block(x,n):
 f,g=1,0
 masks=[(0,0)]
 for j in range(1,n+1):
  masks += [(a+f,c+g) for a,c in masks]
  f,g=f*(x+j),f+g*(x+j)
 q=1
 while f%(3*q)==0:q*=3
 C=g*pow(f//q,-1,q)%q
 d=defaultdict(list)
 for a,c in masks:d[a%q].append((c-a//q*C)%q)
 return F(q**5,len(masks)**6)*sum(triple_energy(v,q) for v in d.values()),q
# Independent toy one-step identity on high target digits, conditional
# Fourier calculation compared to the actual cubes of averaged squares.
def delta(x):return 2 if x%3==0 else -1
def example(x,n):
 energy,q=block(x,n)
 I=0
 while 3**I<q:I+=1
 R=I+1
 d=R+2*I+1
 # For the toy case replace the suffix by g(z)=d(top digit).
 # Force the common quotient low digit to be zero; on its high coset
 # an arbitrary translated suffix need not saturate the Jensen bound.
 if I!=1:return
 N=2**n;D=3**(d-R)
 total=0
 # Evaluate for fixed low environment and all lifts.
 for t in range(q):
  X=x+3**(d-I)*t
  f=1;v=[0]
  for j in range(1,n+1):
   v += [a+f for a in v];f*=X+j
  inv=pow(f//q,-1,3**(d-I))
  for low in range(D):
   ss=0
   for j in range(3**R):
    y=low+D*j
    val=sum(delta((((y-a)//q)*inv)//3**(d-I-1)) for a in v if (y-a)%q==0)
    ss+=val**2
   total+=ss**3
 lhs=F(total,q*D*3**(3*R))*F(q,N)**6
 assert lhs<=8*energy
 return lhs,8*energy
for n in (3,4,5):
 for x in range(0,27,3):
  if block(x,n)[1]==3:assert example(x,n) is not None
print('18 direct one-step inequalities checked')
# Submultiplicative check on complete small masks
for n,m in [(3,3),(3,6),(6,3),(6,6)]:
 for x in range(0,27,3):
  E,Q=block(x,n+m)
  A,a=block(x,n);B,b=block(x+n,m)
  assert Q==a*b and E<=A*B
print('36 small concatenation inequalities checked')
# Weighted Fourier step with three potentially different unit frequencies.
# Compute the moment by integer convolution rather than complex characters.
from random import Random
rng=Random(404)
def example_weighted(q):
 n=12
 c=[rng.randrange(q) for _ in range(n)]
 bound=max(Counter(sum(v)%q for v in product(c,repeat=3)).values())
 freqs=[1,2,4,5]
 coeff=[[rng.randrange(-4,5) for i in c] for u in freqs]
 # Fourier coefficients of the sum over frequencies of squared norms
 E=Counter()
 for f,a in zip(freqs,coeff):
  for i,j in product(range(n),repeat=2):
   E[f*(c[i]-c[j])%q]+=a[i]*a[j]
 lhs=sum(x*y*E[-(u+v)%q] for u,x in E.items() for v,y in E.items())
 assert 0<=lhs<=bound*sum(x*x for a in coeff for x in a)**3
for q in (3,9,27,81):
 for _ in range(25):example_weighted(q)
print('100 weighted multi-frequency examples passed')
