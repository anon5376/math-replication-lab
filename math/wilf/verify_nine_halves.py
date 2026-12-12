#!/usr/bin/env python3
"""Exact arithmetic checks for the 9/2 conductor-ratio extension."""
from fractions import Fraction as F
R0=F(907,1000)
pilo,pihi=F(333,106),F(355,113)
cos=F(98078,100000)
c1,c3=F(872,1000),F(663,1000)
assert 2*R0/pilo < c1**4 and 2*R0/(3*pilo) < c3**4
x=pihi/16
assert 0<x<1 and 1-x*x/2+x**4/24-x**6/720>cos

# All-parent weighted variance extension through q=4.5.
Q=F(9,2)
R=F(883,1000)
C=F(206319,50000)
c=(Q+8)/12
V1,V3=F(90781,100000),F(74279,100000)
l1,l3=F(82017,100000),F(54923,100000)
D=F(53078,100000)
assert c*R0<1 and c-1<c*min(V1,V3,D)
assert 1-R+2*R/pilo<V1**4 and 1-R+2*R/(3*pilo)<V3**4
a,b=R*(c-1),1-R*c
assert D**4>a+b*D and 4*D**3>b
assert 0<l1**4<2*R/pihi-a-b*V1
assert 0<l3**4<2*R/(3*pihi)-a-b*V3
P=(1-cos)*(12*c1+4*c3)-12*l1-4*l3+9*D
T=(1-cos)*(7*c1+2*c3)-7*l1-2*l3+D
assert P<-7 and T<-6 and R<(4/C)**4
M0=F(633,1000); U0=F(25,24)**4
S0,Z0=F(374,1000),F(311,1000)
sig0=1-U0*(1-M0)
assert (2*(Q-4)/(3*(Q-C)))**4>M0
assert Q-C<S0 and Q+2-3*C/2<Z0
assert (Q+8)**4/12**4==U0
assert 3*sig0**2>4*Z0**2
bp=lambda r: 9-4*r-6/r+4/(3*r*r)
bd=lambda r: -4+6/(r*r)-8/(3*r**3)
r0=F(5,6)
assert max(bp(r0)+bd(r0)*(r-r0) for r in [F(3,4),1])<F(2,5)
assert bd(F(3,4))==F(28,81) and bp(F(3,4))==F(10,27)
assert bp(F(1))==F(1,3)
W=F(4,5)+F(3,8)*F(28,81)
assert F(2,5)*Z0**2<F(1,25)
assert 6*F(17,81)*F(3,4)<1
assert (sig0**2/4-F(1,25))*4*(M0/S0-(1-M0)/4)>U0*F(1,25)
assert sig0**2/4-F(2,5)*Z0**2 > F(3,8)*W*S0*Z0
M=(2*(Q-4)/(3*(Q-C)))**4
u=(C/4)**4
z=(Q-4)/2
sigma=1-u*(1-M)
value=sigma**3/12-u*M*z*z*F(10,27)
assert value>0
print('4.5 projection-moment upper bounds:',P,T)
print('4.5 all-parent exact positive endpoint slack:',value)



