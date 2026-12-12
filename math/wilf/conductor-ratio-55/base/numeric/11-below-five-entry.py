from fractions import Fraction as F
E=10**120; eta=F(1,10**24); ell=F(1,10**10); eps=F(1,10**7)
delta=F(1,10**9); zeta=F(1,10**6); dlo,dhi=F(7,10),F(21,20)
m0=F(2,243)*E**4; Qhi=4+dhi
assert 4+dlo==F('4.7') and Qhi==F('5.05') and Qhi+1<7 and Qhi/(1-eta)<6
assert 2*m0/(E*10**30)>E**2
assert 2*Qhi/10**30<eta and Qhi/10**30+F(E,m0)<ell-2*eta
assert 2*eta+2/m0<F(1,10**18) and (1-F(1,E))**-4<1+eta/2
assert 1/(1-eta)<1+2*eta and 16/m0<eta
assert ell+4*(2*eta+2/m0)<delta
assert ell+8*eta+2/m0<eps and 4*ell+20*eta+16/E+10/m0<eps
assert (20*ell+50*eta+60/m0)/dlo<zeta/2 and 12*eta/dlo<zeta/2
assert delta/dlo<zeta and 4*ell+eta+2/m0<zeta
assert 4+dhi/3+delta+6*eta<F('4.468')
assert (4/(Qhi-1+eps))**4>F('.95')
assert dhi+4*eta<F('1.051') and (1+2*eta)*F('1.051')<4
assert F('1.051')*(4-3*F('.95'))+6*eps<4
assert max(F('4.18'),F(1945,1944)*F('4.24'))-4<dlo
assert (4/F('4.13696'))**4>F('.874')+2*eta
assert (4/F('4.1405'))**4>F('.871')+2*eta
print("exact finite entry: seed, c=5m crossover, clipped theta and scaled quartic errors",flush=True)

