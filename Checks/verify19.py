from pathlib import Path
import math
def rows(f):
    return [tuple(map(int,x.split())) for x in Path(f).read_text().splitlines()]
for f,e,n in [('ulog',9,6),('slog',-1,7)]:
    a=rows(f)
    assert sorted(r[:3] for r in a)==[(m,b,e) for m in range(1,362) for b in (0,1)]
    assert all(len(r)==n and r[-1]==0 for r in a)
    print(f,len(a),'residual low fibres',sum(r[5] for r in a),'failures',sum(r[-1] for r in a))
assert sorted(rows('sixlog'))==[(m,0) for m in range(1,20)]
F=lambda x:1+sum(math.prod(range(x+1,x+i+1)) for i in range(1,5))
assert F(70)==27993384 and F(70)%361==0 and (F(89)-F(70))%361==18*19
assert sum(19**k for k in range(1,7))==49659540
print('sixlog, seed and exponent OK')
