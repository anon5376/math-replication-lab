from fractions import Fraction as F
eta=F(1,10**24); eps=F(1,10**7); qmax=F(27,5); a=F(599,1000)
def cubeceil(x):
 L,H=0,10**6
 while H-L>1:
  m=(L+H)//2
  if F(m,10**6)**3>=x:H=m
  else:L=m
 return F(H,10**6)
def clip_test(step=F(1,200)):
 q=F(3); tested=0; low=1
 while q<F('4.401'):
  v=min(q+step,F('4.401')); S=qmax-q; U=(3/q)**3; L=(3/v)**3
  pl=(1-eps)/S; ph=cubeceil(1-a*L)
  if pl<=ph:
   for p in (pl,ph):
    g=(3-U*S)*p-p**3-2*(1-L)
    assert g>F(2,100), (q,p,g,float(g))
    low=min(low,g)
   tested+=1
  q=v
 print('clip cubic bins',tested,'minimum',float(low))
clip_test()
