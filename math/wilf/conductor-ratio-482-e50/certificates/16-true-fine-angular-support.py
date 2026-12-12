from fractions import Fraction as F
r=F('.845'); R=F('.9'); T=F('1.05040'); odd=F('.000363'); even=F('.000298')
hi=F(355,113); e=5*10**10
assert F('.879')*T<1
# Opposite odd fourth-power half-planes for every rho>=.845.
assert r*2/(3*hi)>1-r+odd
# Absolute even radius <.6 before rectangle enumeration.
x=F('.6')
assert x**4>r*(T-1)+(1-r*T)*x+even
assert 4*x**3>1-r*T and T*x>T-1
# Principal first fourth root is within pi/8, and sin(pi/8)<1/2.
assert F(1,2)>F(355,113)/8
print('real E50 fine angular/even box support checked')

