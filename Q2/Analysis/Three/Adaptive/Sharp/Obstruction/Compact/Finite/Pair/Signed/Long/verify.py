from math import prod
from fractions import Fraction as F
from collections import Counter
import sys
sys.path.append('Overlap')
from common import cost
rows=[list(map(int,x.split())) for x in open("Overlap/Ratio/Flow/table")]
assert [r[0] for r in rows]==list(range(6561))
for z,q,w,b,c in rows:
 assert w==384 and b*c<=[270,522,414][z%3]
 assert q>=[99444000,99444000,97788000][z%3]
 if z%3!=2:continue
 # Raw multiplicity for the third alignment
 X=27*z; f=1;g=0;L=[(0,0)]
 for i in range(27):
  if i>=18:L += [(x+f,y+g) for x,y in L]
  f,g=f*(X+i+1),f+g*(X+i+1)
 a=Counter((x%3**14,y%3**10) for x,y in L)
 assert len(a)==384 and max(a.values())==2
guards=[list(map(int,l.split())) for l in open('guard2.txt')]
assert guards==[[z,36864,128] for z in range(2187) if z%9 in [2,5]]
for z in [2,5,2180,2183]:
 N=3**10
 X=27*z+18
 a=[(0,0)]
 f,g=1,0
 for i in range(18):
  a += [(x+f,y+g) for x,y in a]
  f,g=f*(X+i+1),f+g*(X+i+1)
 C=g*pow(f//N,-1,N)%N
 # Generate in increasing first-half order, so first occurrence is least
 seen={};lost=0
 for i in range(512):
  for j in range(512):
   x,y=a[i+512*j]
   tag=x%N,(y-C*(x//N))%N
   lost+=seen.setdefault(tag,i)!=i
 assert lost==36864
print('Third alignment and four independent boundary checks passed.')
P=2**27
A=P-2*(384*2**18-99444000)
B=P-2*(384*2**18-97788000)
C=97788000
Q=A*(A*B*A-10*P**2//64*A)**2*(A*C-P**2//64)
s=F('.2551'); alpha=F('.19')
def above(n,m,t):
 return n**t.denominator>m**t.denominator*3**t.numerator
assert above(Q,1,(1+s)*243/2)
assert above(Q,(540*1044)**3*828**2*414,(1-alpha)*243/2)
print('Block size lower bound',Q)
v=F('.67122');h=1-v
for i in [h,v]:
 m=s*i-alpha*(v-i)
 assert 0<m<i/3
 assert min(s*i-(i-2*h),s*i-(i-h-m))>F('.000016')
assert s*F('1.34242')>F('.34245') and 2*v>F('1.34242')
assert 1/(1-s)>F('1.342462')
Z=[max(cost(x,9,t) for x in range(X,3**t,27)) for X,t in [(0,4),(9,4),(18,5)]]
g=F('.453')
p=(2+2*s-g)*27/2
assert prod(Z)**p.denominator<3**p.numerator
l=F('1.247');b=F('1e-11');eta=F('1e-12')
assert eta<b and 2*eta<100*b
assert min(s*l,1-(1-g)*l)-10000*b*10>F('.3178')
assert F('.71')**80<400*b
assert s-100000*b*10>F('.255')
assert F('.7451')+F('.255')>1
print('Interval, collision and polynomial scale margins passed.')
