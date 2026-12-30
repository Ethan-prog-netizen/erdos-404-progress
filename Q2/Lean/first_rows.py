"""Compute the finite arithmetic coefficients, without assuming a tail theorem."""
from itertools import combinations
from math import isqrt
import argparse

def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p)+1))

def missing(p, r):
    if not prime(p) or r < 1:
        raise ValueError('Expected a prime and a positive precision')
    q = p**r
    if q > 10**7:
        raise ValueError('This reference implementation limits the modulus to 10^7')
    # S_b is the set of optional sums with indices 1 through b-1.
    S = {0}
    bad = []
    for b in range(1, p+1):
        if q-1 not in S:
            bad.append(b)
        if b == p or len(S) == q:
            break
        S = {(-b*(s+e)) % q for s in S for e in (0,1)}
    return bad

def direct(p, r):
    q = p**r
    bad = []
    for b in range(1,p+1):
        x = 1
        terms = []
        for i in range(1,b):
            x *= i-b
            terms.append(x)
        if not any((1+sum(s)) % q == 0 for k in range(b)
                   for s in combinations(terms,k)):
            bad.append(b)
    return bad

def test():
    for p in [2,3,5,7,11,13,17,19]:
        for r in (1,2,3):
            assert direct(p,r) == missing(p,r)
    print('24 independent exhaustive comparisons passed')

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('primes',type=int,nargs='*')
    parser.add_argument('--depth',type=int,default=1)
    parser.add_argument('--test',action='store_true')
    args=parser.parse_args()
    if args.test:
        test()
    for p in args.primes:
        prev=0
        for r in range(1,args.depth+1):
            bad=missing(p,r)
            print(f'p={p} r={r} h={len(bad)} delta={len(bad)-prev} missing={bad}')
            prev=len(bad)
