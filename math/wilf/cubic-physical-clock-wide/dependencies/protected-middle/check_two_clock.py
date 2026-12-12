#!/usr/bin/env python3
from fractions import Fraction as F
from pathlib import Path
from math import factorial,comb
from runpy import run_path
assert __debug__
run_path(str(Path(__file__).with_name('check_pair.py')))
E=3*10**8;Q=F(29,5);eta=F('.002')
x,y,z,w=map(F,('.000058','.0077','.0015','.000009'))
assert E*x*x>1 and E*y**4>1 and E*z**3>1 and E**3*w**5>1
for r,B in zip((4,5,6),(F(5),F(4),F(18,5))):assert B**(r-1)>factorial(r)*(Q/r)**r
assert 1-F(41,E)-x-y*F('12.6')>F('.90')
assert (3/Q)**5 < 1 and (3/Q)**3*F('.90')**2/6>F('.01')
assert 1/(6*F('.90'))<F('.571')**3 and 1/(6*F('.90'))<F('.66')**4
A=F('3.1')
assert Q-3*F('.90')==A
B=list(map(F,('2.1','1.85','1.7')))
for r,b in zip((4,5,6),B):assert b**(r-1)>factorial(r)*(A/r)**r
assert F(141,E)+B[0]*F('.571')*z+B[1]*F('.66')*x+B[2]*w<eta
assert F(62,11)*(1-eta)>F('5.45') and F('5.83')*(1-eta)>Q and 6*(1-eta)>Q
class P(tuple):
 def __new__(cls,x):
  if isinstance(x,(int,F)):x=(F(x),)
  x=list(map(F,x))
  while len(x)>1 and x[-1]==0:x.pop()
  return tuple.__new__(cls,x)
 def __add__(self,b):
  b=P(b); n=max(len(self),len(b))
  return P((self[i] if i<len(self) else 0)+(b[i] if i<len(b) else 0) for i in range(n))
 __radd__=__add__
 def __neg__(self):return P(-x for x in self)
 def __sub__(self,b):return self+-P(b)
 def __rsub__(self,b):return P(b)+-self
 def __mul__(self,b):
  b=P(b);a=[F(0)]*(len(self)+len(b)-1)
  for i,p in enumerate(self):
   for j,q in enumerate(b):a[i+j]+=p*q
  return P(a)
 __rmul__=__mul__
 def __pow__(self,n):
  assert n>=0
  r=P(1)
  for i in range(n):r=r*self
  return r
a=P((0,1));b=1-a
D=3*a-a**3;N=3+12*a-3*a*a
def bounds(p,l,h):
 p=P(p);n=len(p)-1
 q=[sum(p[j]*comb(j,i)*l**(j-i)*(h-l)**i for j in range(i,n+1)) for i in range(n+1)]
 return tuple(sum(q[i]*F(comb(j,i),comb(n,i)) for i in range(j+1)) for j in range(n+1))
def verify(p,l,h,strict):
 N=32
 z=min(min(bounds(p,l+(h-l)*F(j,N),l+(h-l)*F(j+1,N))) for j in range(N))
 assert z>0 if strict else z>=0,(str(z),str(l),str(h),p)
 return z
for name,l,h,Z,W,q0,q1 in (
 ('lower-rational',F('.55'),F(1),N,D,F(5),F('5.45')),
 ('upper-rational',F(300,583),F('.569'),1+a,a*b,F('5.73'),Q),
 ('upper-fixed',F('.569'),F(1),P(F('6.39')),P(1),F('5.73'),Q)):
 verify(W,l,h,True)
 l0=D*Z-N*W
 d0=(2*a+b)*W-b*a*Z
 p1=2*a*a*Z-(6*a+b)*W+b*a*Z
 assert F(1,2)<=l<h<=1
 for p in (Z,3*W-b*Z,d0,l0,2*a**3*Z-l0,p1):
  verify(p,l,h,False)
 for q in (q0,q1):
  F0=4*a**3*((1-eta)*Z-q*W)-(6-q)*(2*l0+a*d0)
  g=verify(F0,l,h,True)
  print('PASS exact whole interval clock price',name,q,(g*10**12).__floor__(),flush=True)
print('EXACT RESTRICTED CUBIC WILF IN BOTH CLOSED CONDUCTOR BANDS PASSED')
