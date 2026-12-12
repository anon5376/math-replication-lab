#!/usr/bin/env python3
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path
assert __debug__
V=run_path(str(Path(__file__).with_name('check_two_clock.py')))
P,a,b,D,N,verify=map(V.get,('P','a','b','D','N','verify'))
eta=F('.002');lo=F('5.551');hi=F('5.73');eps=F(1,10**10)
E=3*10**8
assert E**2>1/eps and (3/F('5.8'))**3*(1-eta)**2/6>F(1,45)
half,A=F(1,2),F('.585')
assert 6*(1-eta)>hi
verify(N-F('5.5')*D,half,F(1),False)
verify(F('6.3')*D-N,half,F(1),False)
# d0/(2 a^2 D) is the nonnegative delta at k_star.
d0=(2*a+b)*D-b*a*N
l0=P(0)
for left,right in ((half,A),(A,F(1))):
 for p in (D,N,3*D-b*N,d0,2*a*a*D-d0,2*a*a*N-(6*a+b)*D+b*a*N):
  verify(p,left,right,False)
for q in (lo,hi):
 left=2*a*a*((1-eta)*N-q*D)
 low=left-((6-q)/2)*d0
 high=left-(14-F(5,2)*q+eta+eps)*d0
 print('PASS exact small-a real middle coverage',q,(verify(low,half,A,True)*10**12).__floor__(),flush=True)
 print('PASS exact same-law protected middle coverage',q,(verify(high,A,F(1),True)*10**12).__floor__(),flush=True)
assert 2*lo-11-eta-eps>0
# The cap has delta <= 1 by the explicit price formula.
K=F('6.3')
assert K*(1-eta)-(6-lo)/2>hi
assert K<2/(1-A)+1/A and 1/(1-A)>2
# p1 is positive since k>=5.5 and u_l+u_h<=3/a.
assert F('5.5')>3/A
# Bound the derivative before k is capped on each actual cell.
for l,h,kmin,dcap in ((A,F('.60'),F('5.75'),F('.33')),(F('.60'),F(2,3),F('5.5'),F('.55')),(F(2,3),F(1),F('5.5'),F(1))):
 verify(N-kmin*D,l,h,False)
 q=1-kmin/2+1/(2*l)
 assert q<0 and 1+(1-h)*q/h<=dcap
 g=(1-eta-(1-l)/(4*l))*kmin*2*l/(3-l*l)-dcap*F(45,2)*(1-l)**2
 assert g>0
 print('PASS exact same-population budget derivative',l,h,(g*10**12).__floor__(),flush=True)
assert lo>F('5.5') and hi<=F('5.8')
print('EXACT PROTECTED TRUE MIDDLE CLOCK CLOSES CUBIC [5.551,5.73] AND JOINS OLD UPPER BAND')
