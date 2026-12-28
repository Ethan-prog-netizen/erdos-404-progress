"""Exact three-row support sizes for the first jump-four block at 19."""
from fractions import Fraction
p=19
q=p**6
s=p**4-3*p
def cover(indices):
    z=1
    mask=(1<<q)-1
    x=1
    for i in range(3*p):
        if i in indices:
            z=(z|z<<x|z>>(q-x))&mask
        x=x*(s+i+1)%q
    return z.bit_count()
left={i for i in range(3*p) if i%p < 9}
for k in (None,9,28,47):
    a=left if k is None else left|{k}
    b=set(range(3*p))-a
    m,n=cover(a),cover(b)
    print(k,m,n,float(Fraction(q,m)),float(Fraction(q,n)),flush=True)
