def hits(p,r,m,L,indices):
 q=p**(r+L-1); a=m*p**r-L*p
 z=1;mask=(1<<q)-1;w=1
 for j in range(L*p):
  if j%p in indices:z=(z|z<<w|z>>(q-w))&mask
  w=w*(a+j+1)%q
 return q-z.bit_count()
if __name__=='__main__':
 for p in [17,19]:
  for r in range(2,6):
   print(p,r,[hits(p,r,m,2,range(p)) for m in range(1,p+1)],flush=True)
