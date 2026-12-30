import numpy as np
from collections import defaultdict,Counter
from itertools import combinations_with_replacement
def groups(X,n):
 a=[(0,0)]
 f,g=1,0
 for j in range(n):
  a+=[(x+f,y+g) for x,y in a]
  f,g=f*(X+j+1),f+g*(X+j+1)
 K=1
 while f%(K*3)==0:K*=3
 C=g*pow(f//K,-1,K)%K
 d=defaultdict(list)
 for i,(x,y) in enumerate(a):d[x%K].append((y-x//K*C)%K)
 return d,K
def stats(X,n):
 d,K=groups(X,n)
 c=Counter()
 for L in d.values():
  cnt=Counter()
  for i,j,k in combinations_with_replacement(range(len(L)),3):
   cnt[(L[i]+L[j]+L[k])%K]+=1 if i==k else 3 if i==j or j==k else 6
  c[max(cnt.values())]+=len(L)
 print(X,n,K,len(d),sum(c[k]*np.log(k) for k in c)/2**n,c.most_common(12))
if __name__=='__main__':
 for n in [9,12,15,18]:stats(27*4-n,n)
