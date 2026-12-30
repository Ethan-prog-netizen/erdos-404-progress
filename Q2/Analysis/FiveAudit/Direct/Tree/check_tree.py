"""Rational exponent checks. Run alongside Relay/check.py."""
from fractions import Fraction as F
for p,A,s,t,c in [(3,22,187,551,1100),(5,8,568,699,1390)]:
    s,t,c=[F(x,1000) for x in [s,t,c]]
    assert s*A>2+s
    assert 2*t>c and t<1
    assert s*(c-t)>c-1
    assert s>F(8,100)
    assert s*c > F(205 if p==3 else 789,1000)
    print('p =',p,'regular margin',s*A-2,'final margin',s*(c-t)-(c-1),
          'parent margin',2*t-c)
