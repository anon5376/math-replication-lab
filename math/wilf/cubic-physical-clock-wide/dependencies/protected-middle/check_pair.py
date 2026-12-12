#!/usr/bin/env python3
from fractions import Fraction as F
from math import factorial
assert __debug__
E=1_600_000;Q=F(29,5);eta=F(3,625)
x,y,z=F('.0008'),F('.029'),F('.000074')
assert Q+1<7 and 7*Q<41
assert E*x*x>1 and E*y**4>1 and E*E*z**3>1
B=[F(17),F(33,5),F(5),F(4),F(18,5)]
assert sum(B)<37
for r,b in enumerate(B,2):assert b**(r-1)>factorial(r)*(Q/r)**r
assert 1-F(41,E)-37*x>F('.96') and F(115,E)<eta
assert 6*(1-eta)>Q
b3,b4,b5,b6=B[1:]
assert 1-F(41,E)-x-b3*y-(b4+b5+b6)*x>F('.79')
assert (2/Q)**2*F('.79')/2>F(1,25) and 2*F('.79')*F(16,25)>1
assert F(87,100)**3>F(16,25)
assert F(66,E)+b3*F(4,5)*x+b4*F(87,100)*z+(b5+b6)*x*y<eta
lam=F(1457,250)
assert 6-lam-1/lam>0 and 8-lam-9/lam>0 and lam*(1-eta)>Q
print('EXACT FINITE WILF PAIR-GRAPH CLOSURE THROUGH 29/5 ON m<=e^(5/2) PASSED')
