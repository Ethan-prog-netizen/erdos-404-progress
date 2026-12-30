"""Independent common-bit count by ternary enumeration of the free subsets."""
from pathlib import Path
from collections import Counter

def score(x,n,m):
    a=1
    coeff=[]
    for j in range(n):
        coeff.append(a)
        a=a*(x+j+1)%m
    # For each free mask enumerate its attainable sums, retaining multiplicities.
    lists=[[0]]
    for a in coeff:
        lists += [v+[(i+a)%m for i in v] for v in lists]
    return sum((max(Counter(v).values())<<n)//len(v) for v in lists)
values=list(map(int,Path('masks.txt').read_text().split()))
assert score(0,10,25)==values[0]
for j in range(25):
    assert score(25*j+10,15,625)==values[j+1]
print('All 26 mask counts agree')
