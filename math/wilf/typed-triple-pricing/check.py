#!/usr/bin/env python3
from fractions import Fraction as F
from math import factorial
from pathlib import Path
from runpy import run_path
assert __debug__
R=Path(__file__).resolve().parent
run_path(str(R/'check_pair.py'))
E=10**7;Q=F(53,10);eta=F(3,500);f=F('.785');k=F(16,3)
x,y,z,w=map(F,('.000317','.018','.00465','.000064'))
assert Q>=5 and Q<=F(29,5) and Q+1<7 and 7*Q<41
assert E*x*x>1 and E*y**4>1 and E*z**3>1 and E**3*w**5>1
B=list(map(F,('4.3','4','3.6')))
for r,b in zip((4,5,6),B):assert b**(r-1)>factorial(r)*(Q/r)**r
assert 1-F(41,E)-x-y*sum(B)>f
assert (3/Q)**3*f**2/6>F(1,100)
assert 1/(6*f)<F('.60')**3 and 1/(6*f)<F('.69')**4
A=F('2.945')
assert Q-3*f<=A
B=list(map(F,('1.95','1.75','1.65')))
for r,b in zip((4,5,6),B):assert b**(r-1)>factorial(r)*(A/r)**r,(r,b)
assert F(141,E)+B[0]*F('.60')*z+B[1]*F('.69')*x+B[2]*w<eta
assert 3/k==F(9,16) and k/3<2
assert 1+(1-3/k)*k/3<2
assert 4*k-(k-1)**2>0 and k*(1-eta)>Q
for a in (F(0),F(1,2),F(3,4),F(1)):
 assert 2-k*a+2*k*a*a/3==F(32,9)*(a-F(3,4))**2
print('EXACT FINITE WILF TYPED-TRIPLE CLOSURE THROUGH 53/10 ON m<=e^(13/4) PASSED')
