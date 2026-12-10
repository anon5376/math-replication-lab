from fractions import Fraction as F
from itertools import product
one=F(1); eps=F(1,10**6)
ROOT=((F(5),F('5.4')),(F('3.091'),F('3.701')),(F('.43'),F(1)),(F('.64'),F(1)))
def excludes(box):
 (ql,qh),(kl,kh),(pl,ph),(ul,uh)=box
 if pl>uh:return True
 ph=min(ph,uh); ul=max(ul,pl)
 S=qh-kl; xm=(kh/3)**3
 U0=min(uh,max(ul,F(2,3)))
 CH=3*pl*(1-pl)**2*xm; CH2=3*pl*(1-pl)*(2-pl)*xm
 CU=3*U0**2*(1-U0)*xm
 CJ=6*min(ph*(uh-pl)*(1-ul),pl*(1-pl)**2/4)*xm
 if S*ph<1-eps:return True
 if (1-2*F(1,10**24))/xm>1-(1-ph)**3-3*pl*(1-uh)**2:return True
 h1=S*ph+CH;h2=S*ph+CH2
 lo=max((ql-4)/2,(ql-2-h1-eps)/2,(2*ql-5-h2-eps)/4)
 hi=min((qh-3)/3,S-1+eps,(S+(qh-3)/2-1+eps)/3,
        S*uh-1+eps,(S*uh+CU-1+eps)/2,(S*(ph+uh)+CJ-2+eps)/2)
 if lo>hi:return True
 return False
STACK=[(ROOT,0)];count=0;md=0
while STACK:
 b,dep=STACK.pop();count+=1;md=max(md,dep)
 if excludes(b): continue
 if dep>=36: raise ValueError('unresolved', [tuple(map(float,x)) for x in b],count)
 i=max(range(4),key=lambda j:b[j][1]-b[j][0])
 l,r=b[i];mid=(l+r)/2
 for z in [(l,mid),(mid,r)]: STACK.append((b[:i]+(z,)+b[i+1:],dep+1))
print('all boxes',count,'depth',md)
