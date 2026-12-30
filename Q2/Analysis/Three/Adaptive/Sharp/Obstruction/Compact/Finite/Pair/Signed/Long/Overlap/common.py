from collections import Counter
from math import log
def cost(X,n,t):
 P=1
 mods=3**t
 v=[0]
 for j in range(n):
  v+=[(x+P)%mods for x in v]
  P=P*(X+j+1)%mods
 Z=0
 for U in range(2**n):
  c=Counter()
  a=U
  while True:
   c[v[a]]+=1
   if not a:break
   a=(a-1)&U
  Z+=max(c.values())*2**(n-U.bit_count())
 return Z
if __name__=='__main__':
 for X,t in [(0,4),(9,4),(18,5)]:
  z=cost(X,9,t)
  print(z,2.5068-log(z,3)/4.5)
