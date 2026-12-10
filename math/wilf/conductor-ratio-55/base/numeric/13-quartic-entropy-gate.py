from fractions import Fraction as F
eta=F(1,10**24); KLOW=F('4.13696'); KGATE=F('4.1405'); KHI=F('4.24')
LAM=F(1945,1944); PHT=F('4.18')
def verify_quartic_entropy_source_constants():
 pl,pu=F(333,106),F(355,113); rad=F(1,9)
 c1,c3,l1,l3,b,co=map(F,['.894','.679','.8514','.5638','.5774','.9807'])
 assert c1**4>2/pl and c3**4>2/(3*pl)
 assert l1**4<2/pu-rad and l3**4<2/(3*pu)-rad and b**4>rad
 assert 1-(pu/16)**2/2>co
 assert (1-co)*(12*c1+4*c3)-12*l1-4*l3+9*b<-7
 assert (1-co)*(7*c1+2*c3)-7*l1-2*l3+b<-6
 print("quartic entropy phase constants checked",flush=True)
verify_quartic_entropy_source_constants()
assert (4/KLOW)**4>F('.874')+2*eta
assert (4/KGATE)**4>F('.871')+2*eta
ex=(F(1,18)-eta)**2/6
assert (1-eta)*(1+ex+ex*ex/2)>LAM >1
assert max(PHT,LAM*KHI)-4<F(7,10)  # height coefficient is positive on the entire D band
