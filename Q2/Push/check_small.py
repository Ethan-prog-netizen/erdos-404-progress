"""Exhaustive finite checks only. No inference about untested primes."""
def sums(p,k,a,initial):
    q=p**k
    mask=(1<<q)-1
    bits=1<<initial
    t=1
    j=0
    if not initial: bits=3
    while True:
        j+=1
        t=t*(a+j)%q
        if t==0: return bits
        bits |= ((bits<<t)&mask)|(bits>>(q-t))
        if bits==mask:return bits

def missing(p,k):
    q=p**k
    # Compute independently by the recursion for S_b.
    S={0}
    bad=set()
    for b in range(1,p+1):
        if q-1 not in S: bad.add(b)
        S={-b*(v+i)%q for v in S for i in (0,1)}
    return bad

def check(p):
    k=0
    prev=set()
    while p**(k+1)<=30000:
        if k and not all(sums(p,k,p*w,0)==(1<<(p**k))-1 for w in range(p**(k-1))):
            print('first uncovered tail depth in tested range',p,k)
            break
        bad=missing(p,k+1)
        q=p**(k+1)
        actual={a for a in range(1,q+1) if not sums(p,k+1,a,1)&1 and
                (k==0 or sums(p,k,a,1)&1)}
        expected={(-b-1)%q+1 for b in bad-prev}
        assert actual==expected, (p,k,actual,expected)
        print(p,k,q,len(actual))
        prev=bad
        k+=1
    return k

if __name__=='__main__':
    assert __debug__
    print('prime gain period exact-class-count')
    print('Checks passed',sum(check(p) for p in [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101]))
