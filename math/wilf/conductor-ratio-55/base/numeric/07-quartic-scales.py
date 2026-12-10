from fractions import Fraction as F
E=10**120; eta=F(1,10**24); ell=F(1,10**10); delta=F(1,10**9); eps=F(1,10**7); zeta=F(1,10**6)
m0=F(2,243)*E**4; K=F(106,25); Dmax=F(7,5); Qmax=4+Dmax
assert (1-F(1,E))**-4<1+eta/2 and 1/(1-eta)<1+2*eta
assert 4*(1-eta)>F('3.999') and Qmax/(1-eta)<6
assert 11*F(1,10**30)<eta and Qmax/10**30+F(E,m0)<ell-2*eta
assert 2*m0/(E*10**30)>E**2 and F(16,1)/m0<eta
assert ell+4*(2*eta+2/m0)<delta
assert ell+8*eta+2/m0<eps and 4*ell+20*eta+16/E+10/m0<eps
assert (4/(Qmax-1+eps))**4>F('.68') and F('1.401')*(4-3*F('.68'))+6*eps<4
assert 20*ell+50*eta+60/m0<zeta/2 and 12*eta<zeta/2 and 4*ell+eta+2/m0<zeta
assert 4+Dmax/3+delta+6*eta<F('4.468')
S=1-(K-4)/Dmax
assert (F(1,3)-zeta)/S>F('.40') and (F(5,9)-zeta)/S>F('.67')
assert K/(4*(1-eta))<K/4+F(1,10**8)
r=(4/K)**4; R=F('.874')+2*eta
assert r/24>F('.033') and R/24<F('.036417')
print('finite constants verified; coarse final m/e^4 edges:',float(r/24),float(R/24))
