from fractions import Fraction as F
r,h=F(".832"),F(".843")
T=F("1.0512");Tw=F("1.0806")
K=F(".765");eps=F(".000228");pL,pU=F(333,106),F(355,113)
assert K**4>(1-r*Tw)*K+h*(Tw-1)+2*h/(3*pL)+eps and 4*K**3>1-r*Tw
edge=(1-r*T)*K+h*(T-1)+eps
q=2*r/(3*pU)
y=F(".62")
sj=4*y*(1-y*y)/(1+y*y)**2
assert 2*y>1-y*y and y<1   # atan(y) is between pi/8 and pi/4
assert edge<q*sj
assert q-edge>8*F(".260")**4
print("strict physical third signed angular sector",float(q*sj-edge),float(q-edge),float(sj))
