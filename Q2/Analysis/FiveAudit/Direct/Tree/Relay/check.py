from collections import Counter
from math import prod,log
def check(p,w,n,t):
    X=p*w
    a,b=1,0
    sums=[(0,0)]
    for i in range(1,p*n+1):
        sums += [(x+a,y+b) for x,y in sums]
        a,b=a*(X+i),a+b*(X+i)
    m=p**t
    assert a%m==0 and b%p**(n-1)==0
    if a%(p*m):
        d=b*pow(a//m,-1,m)%m
        tags={(x%m,(y-x//m*d)%m) for x,y in sums}
    else:
        tags={(x%(p*m),y%p**(n-1)) for x,y in sums}
    bins=Counter(x%p**n for x,y in tags)
    if p==3:
        assert max(bins.values())*22<=len(tags)
        counts=Counter(x%81 for x,y in tags)
        assert 81*sum(z*z for z in counts.values())*6 <= 7*len(tags)**2
    else:
        assert max(bins.values())*(19 if n==2 else 90)<=len(tags)
    return len(tags), max(bins.values())/len(tags)
for p in (3,5):
    cases=[(2,0,2),(3,2,4)] if p==5 else [(3,0,4)]
    total=0
    Q=1
    period=3 if p==3 else 25
    for n,start,t in cases:
        size=p**(2*t-(n-1)-2)
        vals=[check(p,start+p*i,n,t) for i in range(size)]
        print(p,n,size,Counter(x for x,y in vals),max(y for x,y in vals),flush=True)
        for value,num in Counter(x for x,y in vals).items():
            assert num*period%size==0
            Q*=value**(num*period//size)
        total+=sum(log(x,p) for x,y in vals)/size
    sigma=total*(p-1)/p**2-1
    print(sigma,1/(1-sigma/2),flush=True)

    bound=1187 if p==3 else 1568
    assert Q**(1000*(p-1)) > p**(bound*period*p*p)
    assert (7**6 < 3*6**6) and 1710**16>5**72
    l,c,j,r=(93,110,105,1) if p==3 else (284,139,130,2)
    assert (1000-l)*c<100000
    assert l*j>(2000+l)*r+1000*(j+r-100)
    print("Exact inequalities verified",flush=True)
