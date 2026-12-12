"""Exact bootstrap constants for the complete 110*m <= e**4 band."""
from fractions import Fraction as F
e=3*10**8;Q=F(29,5)
u=F('.000058');v=F('.0015');w=F('.000009')
assert e*u**2>1 and e*v**3>1 and e**3*w**5>1
b=tuple(map(F,('4.74','4','3.6')))
from math import factorial
t=tuple(map(F,('.9894','.00939','.000574')))
for r,c,z in zip((4,5,6),b,t):
    assert c**(r-1)>factorial(r)*(Q/r)**r
    assert 110*e**(r-4)*z**(r-1)>c**(r-1)
assert 41*F(1,e)+u+sum(t)<1-F(1,2000)
R=F(1000,3)
assert R==1/(6*F(1,2000)) and R<min(7**3,5**4,4**5)
assert 41*F(1,e)+u+5*7*v+4*5*u+F('3.6')*4*w<F(1,10)
print('EXACT FINITE CUBIC BOOTSTRAP FOR 110 M <= E^4',flush=True)
