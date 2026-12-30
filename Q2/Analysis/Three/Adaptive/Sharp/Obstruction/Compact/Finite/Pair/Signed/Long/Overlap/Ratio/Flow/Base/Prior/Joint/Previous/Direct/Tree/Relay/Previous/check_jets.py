"""Exact enumeration in Z_5[e]/(e^2) with finite residue representatives."""
from collections import Counter

def check(w,n):
    X=5*w
    a,b=1,0
    sums=[(0,0)]
    for i in range(1,5*n+1):
        sums += [(x+a,y+b) for x,y in sums]
        a,b=a*(X+i),a+b*(X+i)
    assert a%125==0
    if n==3 or a%625:
        assert a%625 and b%(25 if n==3 else 5)==0
        c=b*pow(a//125,-1,125)%125
        tags={(x%125,(y-x//125*c)%125) for x,y in sums}
    else:
        assert b%5==0
        tags={(x%625,y%5) for x,y in sums}
    bins=Counter(x%(5**n) for x,y in tags)
    assert len(bins)==5**n
    assert len(tags)>=(7200 if n==3 else 608)
    assert max(bins.values())*(80 if n==3 else 16)<=len(tags)
    return len(tags)

if __name__=='__main__':
    for n,start,count in [(3,0,25),(2,3,125)]:
        print(n,sorted(Counter(check(start+5*i,n) for i in range(count)).items()))
    # sigma > 0.5202, alpha < 0.29, sigma_3 > 0.0872
    assert (7200*608)**800>5**7601
    assert (80*16)**16>5**71
    assert 6**2500>3**4077
    assert 135*(20000-5202)<2000000 and 1045*(20000-872)<20000000
    print('All checks passed')
