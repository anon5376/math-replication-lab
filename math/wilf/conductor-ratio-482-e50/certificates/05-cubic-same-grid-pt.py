from fractions import Fraction as F
pi_lower,pi_upper=F(333,106),F(355,113)
eps=F(34,10**5)
for rank,R,c1,c3,l1,l3,di,co in [
 (3,F('.914'),F('.83487'),F('.57887'),F('.791327'),F('.475654'),F('.441982'),F('.965925')),
 (4,F('.907'),F('.872'),F('.663'),F('.8338'),F('.5610'),F('.5528'),F('.98'))]:
 B=1-R+eps
 Ahi,Alo=2*R/pi_lower,2*R/pi_upper
 assert c1**rank>Ahi and c3**rank>Ahi/3
 assert l1**rank<Alo-B and l3**rank<Alo/3-B and di**rank>B
 assert (1-co)*(12*c1+4*c3)-12*l1-4*l3+9*di<-7
 if rank==3:
  assert F('2.449489')**2<6 and F('1.414213')**2<2 and (F('2.449489')+F('1.414213'))/4>co
  assert -7*l1-2*l3+di<-6
 else:
  assert F('.707')**2<F(1,2) and F('.922')**2<(1+F('.707'))/2 and co**2<(1+F('.922'))/2
  assert (1-co)*(7*c1+2*c3)-7*l1-2*l3+di<-6
assert F('.47')**4<F(1,20)-F(1,10**8)
assert 4*F('.47')**3*F('.38')>F(1,10)
# cos(3pi/8) = sqrt((1-1/sqrt(2))/2) > .38
assert F('.708')**2>F(1,2) and F('.38')**2<(1-F('.708'))/2
print('Unconditioned cubic and quartic moment checks pass')

