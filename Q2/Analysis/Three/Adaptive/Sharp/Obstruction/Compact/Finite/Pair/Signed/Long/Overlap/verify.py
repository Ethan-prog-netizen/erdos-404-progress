from collections import Counter
from fractions import Fraction as F
from math import prod
def masks(X,i,j):
 a=[(0,0)]
 f,g=1,0
 for k in range(j):
  if k>=i:a += [(x+f,y+g) for x,y in a]
  f,g=f*(X+k+1),f+g*(X+k+1)
 return a,f,g
def classify(X,i,j,N):
 a,f,g=masks(X,i,j)
 K=3**(13 if j==27 else 9)
 assert f%K==0 and (f//K)%3!=0
 C=g*pow(f//K,-1,N)%N
 return [(x%K,(y-x//K*C)%N) for x,y in a]
rows=[list(map(int,x.split())) for x in open('Ratio/Flow/table')]
for z,q,w,b,c in rows:
 if z%3==2:
  assert q>=97788000 and b*c<=414
  continue
 t=Counter(classify(27*z,18,27,3**11))
 assert len(t)==w==384 and max(t.values())==2
 assert q>=99444000 and b*c<=[270,522][z%3]
print('Verified suffix multiplicities and table bounds')
from common import cost
guards=[list(map(int,l.split())) for l in open("guards")]
assert [z for z,n,m in guards]==[z for z in range(729) if z%3!=2]
assert all(n==4096*(z%3) for z,n,m in guards)
for z in [0,1,3,4,726,727]:
 seen={}
 n=0
 for mask,t in enumerate(classify(27*z+18,0,18,3**9)):
  if t not in seen: seen[t]=[]
  seen[t].append(mask%512)
 for seq in seen.values():
  n+=len(seq)-seq.count(min(seq))
 assert n==4096*(z%3)
print('Guard table passed, six independent replays')
s=F('.2534');a=F('.19')
Q=(2**27-2*(384*2**18-99444000))**2*97788000-2**75
def above(n,x):
 return n**x.denominator>3**x.numerator
assert above(Q,(1+s)*81/2)
T=540*1044*414
assert Q**200>T**200*3**6561
v=F('.6697');h=1-v
assert 1/(1-s)>F('1.339405')
for i in [h,v]:
 m=s*i-a*(v-i)
 assert 0<m<i/3
 assert min(s*i-(i-2*h),s*i-(i-h-m))>F('.0000039')
assert 2*v>F('1.33938') and s*F('1.33938')>F('.33939')
print("Triple count and slope margins passed")
Z=[max(cost(x,9,t) for x in range(X,3**t,27)) for X,t in [(0,4),(9,4),(18,5)]]
assert Z==[27325,26788,24020]
g=F('.45')
p=(2+2*s-g)*27/2
assert prod(Z)**p.denominator<3**p.numerator
l=F('1.24')
assert min(s*l,1-(1-g)*l)>F('.314')
print('Common-bit costs and late collision margins passed',Z)
