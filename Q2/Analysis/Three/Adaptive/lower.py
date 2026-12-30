from fractions import Fraction as F
from math import prod
P=2**27
A=P-2*(384*2**18-99444000)
B=A-3312000
C=97788000
L=2**18
out=[[],[],[]]
profiles=[]
for j,row in enumerate(open('lowtable')):
    k,*counts=map(int,row.split())
    assert k==j and len(counts)==6561 and sum(counts)==L
    profiles.append(counts)
for k,H,b,T,ex,M in (map(int,row.split()) for row in open('suffixes')):
    if k%3:
        N=A*(A*B-10*P**2//64)
        D=P*B*(P-A)
        F0=P*B*(P-A)
        both=B*(P-A)**2
        q=3**40
    else:
        N=A*(A*C-P**2//64)
        D=P*C*(P-A)
        F0=P*C*(P-A)
        both=C*(P-A)**2
        q=3**41
    assert T*L+ex>=H
    a=profiles[(k-1)%81]
    vals=[]
    for cap in (50,55,60,65,70):
        h=[min(cap,i) for i in a]
        mean=F(sum(i*t*t for i,t in zip(a,h)),L)
        w2=F(sum(t*t for t in h),6561)
        w3=F(sum(t**3 for t in h),6561)
        score=mean*((N+D)*(H-ex)-D*L*T)-F0*(cap**2*H-mean*(H-ex))-both*mean*(H-ex)-2*M*M*q*L*b*w2
        vals.append(6*score**3/(N**3*L**3*H**2*w3**2))
    if k%9:out[k%3].append(max(vals))
for a in out:print(len(a),float(min(a)),float(max(a)),float(prod(a))**(1/len(a)))
small=[]
for a in profiles[81:]:
    vals=[]
    for cap in (50,55,60,65,70):
        h=[min(cap,i) for i in a]
        mean=F(sum(i*t*t for i,t in zip(a,h)),L)
        w2=F(sum(t*t for t in h),6561)
        w3=F(sum(t**3 for t in h),6561)
        vals.append(6*((mean*P*3/2-3*(P-A)*cap**2-8*3**13*w2)/A)**3/w3**2)
    small.append(max(vals))
print('27 crude',float(min(small)))
assert len(profiles)==162 and len(small)==81 and min(small)>20
for i,t in enumerate([F('40.1'),F('35.0'),F('35.1')]):
    assert len(out[i])==[54,81,81][i] and prod(out[i])>t**len(out[i])
assert 6*(1-F(2*3**30,A*C-P**2//64))**3>5
assert (35**3*F('35.1')**3*F('40.1')**2)**729*20**728*5**648>F('27.5')**7290
print('Combined floor above 27.5')
