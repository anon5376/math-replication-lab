from fractions import Fraction as F
from math import comb
eta=F(1,10**24); err=F(1,10**6)
ROOT=((F(1),F('1.4')),(F('4.24'),F('4.468')),(F('.40'),F(1)),(F('.67'),F(1)))
def mode(l,h,j):
 x=min(h,max(l,F(j,4)))
 return comb(4,j)*x**j*(1-x)**(4-j)
def excludes(box):
 (dl,dh),(kl,kh),(pl,ph),(ul,uh)=box
 if pl>uh:return True
 ph=min(ph,uh); ul=max(ul,pl)
 S=1-(kl-4)/dh; R=(kh/4)**4
 pl=max(pl,(F(1,3)-err)/S); ul=max(ul,pl,(F(5,9)-err)/S)
 if pl>ph or ul>uh:return True
 if S*ph<F(1,3)-err or S*uh<F(5,9)-err:return True
 if (1-2*eta)/R>1-(1-ph)**4-4*pl*(1-uh)**3:return True
 H=[mode(pl,ph,j) for j in (1,2,3)]
 H[0]=min(H[0]-4*pl*(1-uh)**3,4*ph*((1-pl)**3-(1-uh)**3))
 
 diff=max(0,ul-ph)
 U=[mode(ul,uh,j)-comb(4,j)*diff**j*(1-uh)**(4-j) for j in (2,3)]
 acap=(1-pl**4)*R+err
 ha=F(1) if acap>=1 else (1+acap/dl)/4
 joint=min(12*ph*(uh-pl)*(1-ul)**2,F(16,9)*pl*(1-pl)**3)
 def cap(p,C=0):
  assert C>=0
  n=max((z/4)**4*C-(z-4)*p for z in (kl,kh))
  return p+n/(dl if n>=0 else dh)+err
 hp=cap(ph); up=cap(uh)
 # Each tuple is an interval in a and the affine forms w=w0+w1*a, I=I0+I1*a.
 for dl0,dh0,w0,w1,I0,I1 in [
   (F(1,4),F(1,3),F(1,3),0,F(4,3),-2),
   (F(1,3),F(1,2),F(0),1,F(2,3),0),
   (F(1,2),F(1),F(0),1,F(1,3),F(2,3))]:
  l=dl0; h=min(dh0,1/dl,ha)
  cond=[(w0,w1,hp),(I0,I1,S+err)]
  for n in (1,2,3):
   cond.append((w0,w1+n,cap(ph,sum((n-j)*H[j] for j in range(n)))))
  for n in (1,2,3):
   cond.append((w0+F(n,3),w1-F(n,3),cap(uh,sum((n-1-j)*U[j] for j in range(n-1)))))
  cond.append((2*w0+F(2,3),2*w1-F(2,3),cap(ph+uh,joint)))
  for c,m,C in cond:
   if m>0:h=min(h,(C-c)/m)
   elif m<0:l=max(l,(C-c)/m)
   elif c>C:l=F(2);h=F(0)
   if l>h:break
  if l<=h:return False
 return True
a=[(ROOT,0)]; n=0; depthmax=0
while a:
 B,d=a.pop();n+=1;depthmax=max(depthmax,d)
 if excludes(B):continue
 if d>=54:raise ValueError('unresolved',n,d,[(float(l),float(h)) for l,h in B])
 j=max(range(4),key=lambda i: B[i][1]-B[i][0])
 l,h=B[j];mid=(l+h)/2
 for new in [(l,mid),(mid,h)]:a.append((B[:j]+(new,)+B[j+1:],d+1))
print('quartic closed boxes',n,'maximum depth',depthmax)
