from fractions import Fraction as F
from math import factorial,isqrt
U,L=F(355,113),F(333,106)
eta=F(".002605");J=eta/(1-eta); piU=F(355,113); mesh=F(1,10**10)
eps=J+mesh
def up_exp(x,N=12):
 assert 0<=x<1
 return sum(x**k/factorial(k) for k in range(N))+x**N/factorial(N)/(1-x/(N+1))
def cells(l,h,n):
 return [(l+(h-l)*k/n,l+(h-l)*(k+1)/n) for k in range(n)]
def root_bound(x,j,d=10**8):
 l,h=0,d
 assert 0<x<1
 while h-l>1:
  m=(h+l)//2
  if F(m,d)**j<=x:l=m
  else:h=m
 return F(l,d),F(h,d)
for d in ('.0188',):
 j=3;D=F(d);nm=220
 E=up_exp(D)
 c=1-E**(-(j-1)); b=E-E**(-(j-1)); w1=2/U-J*(1-2/U)-mesh; w3=2/(3*U)-J*(1-2/(3*U))-mesh
 assert w1<(j-1)*E**(-j) and w3<(j-1)*E**(-j)
 first=E*w1-b-c; even=b+c+E*eps
 AL=root_bound(first*first,j)[0]; B=root_bound(even,j)[1]
 assert 0<AL**j<first*first and B**j>even and B<AL
 AH=(1+B)/2
 def third(Ah):
  m=Ah**2 if j==4 else Ah*root_bound(Ah,2)[1]
  k=E*w1-c-m
  B3=4*k**3/b**2-3*k if k>=b/2 else -b
  v=E*w3-c+B3
  assert v>0
  return root_bound(v,j)[0]
 ul0=min(F(0),(1-AL)*(4*AL-3))
 tested=0; best=None
 for al,ah in cells(AL,AH,nm):
  C=third(ah)
  assert C>1-al
  assert 2*C*(1-al) < al*(2*ul0+4*(1-B)**2)
  pl,ph=1-ah,1-al
  for xl,xh in cells(2*AL-1,B,260):
   if xh<2*al-1:continue
   ul,uh=xl-ah,xh-al
   assert uh<0
   vl=max(F(0),min(B*B-xh*xh,pl*pl-ul*ul))
   vh=min(B*B-xl*xl,ph*ph-uh*uh)
   if vh<0:continue
   up=ah*ph+2*uh*pl-uh*uh+vh
   dn=al*pl+2*ul*ph-ul*ul+vl
   rp=C*pl-ph*ph+uh*uh+vl
   assert dn<=up and rp>0
   gap=rp*rp-ah*(max(up*up,dn*dn)+4*vh*(1-xl)**2)
   assert gap>0,(al,ah,xl,xh,gap)
   tested+=1;best=gap if best is None else min(best,gap)
 assert tested>25000
 print('true omitted-semicircle conditional third',j,D,tested,float(best),'G',1+D/j,flush=True)

