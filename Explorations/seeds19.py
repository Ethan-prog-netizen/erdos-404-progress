from math import factorial
p=19
counts=[1]+[0]*(p-1)
for a in reversed(range(1,p)):
    w=factorial(a)%p
    print(a,counts[-w])
    counts=[counts[i]+counts[i-w] for i in range(p)]
