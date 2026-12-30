"""Exact arithmetic for the discrepancy estimates, independent of floating point."""
from fractions import Fraction as F
s=F('0.21862')
v,c=F('.630501'),F('1.261')
h=1-v
t,l,m=F('.455'),F('.06'),F('.00001')
small=F('.0000001')
print('low shell margin',s*v/2-(1+s/2)*l)
assert s*v/2-(1+s/2)*l>F('.0022') and v+l<1
# slope second moment for low archimedean frequencies and shifted tests
a=F('.002')
assert t-a>v/2
print('short progression margin',s*(t-a)-(t-h))
assert s*(t-a)-(t-h)>F('.013')
# Direct absolute-error transfer with comparison precision m
p=[]
for i in [h,v]:
    d=s*i-F('.17')*(v-i)
    p+=[s*i-u for u in [2*(i-h)-(i+d)/2,i-h-9*d/10,i-h-7*d/10-i/20]]
print('squared high shell margin',min(p),'low shell rate',s*m/2)
assert min(p)/2>F('.000003') and s*m/2>F('.000001')
assert 2*v>c and c-v>t
assert F('.0000005')>2*small
assert s*v-m>F('.1378') and s*(c-v)-small>F('.1378')
print('density exponents after selection',s*v-m,s*(c-v)-small)
assert l+m<s*v-m-small
assert F('.219')*v<t
print('full-resolution support exponent upper bound', F('.219')*v)
print('All margin checks passed')
assert F('.013')-2*F('.004')-2*a>0
assert F('.004')-a/2-m>F('.001')
assert v+l<1 and t-a>m
print('Mixed frequency and interval checks passed')
