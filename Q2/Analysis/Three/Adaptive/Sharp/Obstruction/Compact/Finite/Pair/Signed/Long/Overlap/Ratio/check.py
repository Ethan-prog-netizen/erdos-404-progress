from fractions import Fraction as F
from math import prod
q=[int(x.split()[1]) for x in open("Flow/table")]
assert len(q)==6561
P=prod(q)
# 2 log_3 P lies strictly between 219987.19 and 219987.20
t=10**12
u=P*t//3**109993
assert 3**119*t**200<u**200<(u+1)**200<3**120*t**200
lo=F(21998719,100*27*6561)-1
hi=F(21998720,100*27*6561)-1
assert F("1.31897258")<1/(1-lo)<1/(1-hi)<F("1.31897269")
print(float(lo),float(hi),float(1/(1-lo)),float(1/(1-hi)))
s=F(4760,19683)
a=F('.19')
v=F('.65948');h=1-v;c=F('1.318958')
e=F('.000001');d=e/2;m=F('.0001')
assert s<lo<hi<F(1,3) and 2*v>c+e and F('.67')-v>m
for i in [h,v]:
 M=s*i-a*(v-i)
 assert 0<M<i/3
 margins=[s*i-(2*(i-h)-i),s*i-(i-h-M)]
 print("Squared margins",*[float(x) for x in margins])
 assert min(margins)>F('.000008')
assert (F('.000008')-(1+s)*e)/2-e>F('.000002')
assert s*m/2>F('.00001')
assert (s*(F('.67')-v)-e)/2-e>F('.001')
assert s*d/2>F('.00000005')
assert s*c-d>F('.31895')
print('Flow margins passed',float(s*c-d))
