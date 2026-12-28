"""Check four rows one low digit at a time. Python 3.10+."""
from math import gcd
p=19
q=p**6
mask=(1<<q)-1
def check4(m,right):
    s=m*p**4-4*p
    x=1
    sums=[0]
    z=1
    for i in range(4*p):
        if (i%p>=9)==right:
            if i<p:
                sums += [(a+x)%(p*q) for a in sums]
            else:
                assert x%p==0
                w=x//p
                z=(z|z<<w|z>>(q-w))&mask
        x=x*(s+i+1)%(p*q)
    counts=[]
    for r in range(p):
        a=0
        for k,t in enumerate((u//p for u in sums if u%p==r),1):
            a=(a|z<<t|z>>(q-t))&mask
            if a==mask:
                counts.append(k)
                break
        else:
            raise ValueError((m,right,r,q-a.bit_count()))
    print(m,right,q-z.bit_count(),max(counts),sum(counts),flush=True)
if __name__=='__main__':
    for m in range(1,20):
        for b in (False,True):
            check4(m,b)
