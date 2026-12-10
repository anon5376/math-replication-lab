from fractions import Fraction as F
E=10**120
eta=F(1,10**24); ell=F(1,10**10); eps=F(1,10**7); zeta=F(1,10**6)
delta=F(1,10**9); small=F(1,10**18)
Dlo,Dhi=F(21,20),F(5,4); Qlo,Qhi=4+Dlo,4+Dhi
m0=F(2,243)*E**4
assert (Qlo,Qhi)==(F(101,20),F(21,4)) and 5<=Qlo<=Qhi<=F(27,5)
assert 1<=Dlo<=Dhi<=F(7,5) and Qhi+1<7 and Qhi/(1-eta)<6
assert 2*m0/(E*10**30)>E**2
assert 2*Qhi/10**30<eta and Qhi/10**30+F(E,m0)<ell-2*eta
assert (1-F(1,E))**-4<1+eta/2 and 1/(1-eta)<1+2*eta and 16/m0<eta
assert 2*eta+2/m0<small and ell+4*(2*eta+2/m0)<delta
assert ell+8*eta+2/m0<eps and 4*ell+20*eta+16/E+10/m0<eps
assert 20*ell+50*eta+60/m0<zeta/2 and 12*eta<zeta/2
Sclip=Dhi+4*eta
assert Sclip<F('1.251') and (1+2*eta)*Sclip<4
assert (4/(Qhi-1+eps))**4>F('.78')
assert F('1.251')*(4-3*F('.78'))+6*eps<4
assert 4+Dhi/3+delta+6*eta<F('4.468') and Dlo-F('.24')==F('.81')
assert 1/Dlo==F(20,21)<1 and -1/Dlo>-1 and Dhi/3<1
Klow,Kg=F('4.13696'),F('4.1405')
assert (4/Klow)**4>F('.874')+2*eta and (4/Kg)**4>F('.871')+2*eta
S=1-(Klow-4)/Dhi
assert (F(1,3)-zeta)/S>F('.36') and (F(5,9)-zeta)/S>F('.61')
print("entry arithmetic: finite seed, theta clipping, structural domain and [5.05,5.25] graph roots passed",flush=True)

