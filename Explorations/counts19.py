from math import prod
p=19
def minimum(m,r):
    s=m*p**r-r*p
    q=p**(2*r-1)
    counts=[1]+[0]*(q-1)
    x=1
    for i in range(r*p):
        counts=[a+b for a,b in zip(counts,counts[-x:]+counts[:-x])]
        x=x*(s+i+1)%q
    assert sum(counts)==2**(r*p)
    return min(counts)
n4=p
n3=p**2-n4
n2=p**3-n3-n4
n1=p**4-1-4*n4-3*n3-2*n2
print(n1,n2,n3,n4)
a=minimum(1,1)
b=[minimum(m,2) for m in range(1,p)]
print(a,b)
N=a**n1 * prod(b)**(p**2) * 2**(30*n3+40*n4)
print('floor log2',N.bit_length()-1)
print('digits',n1+3*n2+5*n3+7*n4)
