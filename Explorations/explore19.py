from math import prod
from itertools import combinations
for p in (17,19):
 q=p*p
 v=[(-1)**i*prod(range(p-i,p))%q for i in range(p)]
 def cover(S):
  z=1
  for i in S:
   r=v[i];z=(z|z<<r|z>>(q-r))&((1<<q)-1)
  return z
 best=both=one=0;tested=0
 for S in combinations(range(p),p//2):
  tested+=1
  x=cover(S); y=cover(set(range(p))-set(S))
  nx=x.bit_count();ny=y.bit_count()
  if nx>one:one=nx;s=S
  if min(nx,ny)>both:both=min(nx,ny);b=S
  if ny==q and nx>best:best=nx;t=S
 print(p,tested,one,s,both,b,best,t if best else None)
