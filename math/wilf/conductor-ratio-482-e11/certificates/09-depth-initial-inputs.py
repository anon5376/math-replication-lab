from fractions import Fraction as F
E=10**11; m0=F(E**3,15); Q=F(4); C=F(215445,10**9);B=F(177829,10**8)
rough=F('.06'); first=F(755,10**7); pre=F(466,10**7)
assert E*C**3>=1 and E*B**4>=1
# Q<=4 has no rank five. Genuine rank-two parents spend their own low budget.
assert ((Q-3*(1-rough))/4)**4*24*F(1,5)<F('.35')**3
assert 35/F(E)+F('.35')*C<first and 2*F('.914')*first+4*F(355,113)/m0<F(34,10**5)
R=F('.914');k=F('3.11065');G=F(7547,7500);assert R*k**3<27*G**3
assert ((Q-(1-first)*k)/4)**4*24*(R/6)<F('.216')**3
assert 35/F(E)+F('.216')*C<pre
assert 20/F(E)+B**2<pre
assert (1-pre)**4>F('.95')
r=F('.95'); assert F('.474')**4>1-r+5*pre and r*F(7,11)-(1-r+5*pre)>((1+F('.474'))/2)**2
assert (3*G*(1-pre))**3>F('3.110')**3*R
assert F(2,15)>C**2 and 3*(1-pre)>2 and 4*C+E/m0<1
lam=F(909,10**6)
assert pre+4*C+2/m0<lam
post=pre+8*C
p0=F('.561')
assert (1-2*p0)*F('.5')+p0*(F('.11065')-F(177,10**11))>pre+4*C+2/m0
J=F(106,10**4)
color=3*lam+4*(post+2/m0)+10*pre
unc=lam+3*(pre+4*C+2/m0)+F(177,10**11)
assert color<J and unc<J and F('3.25')+unc<F('3.254')
assert 9/F('3.254')**2>F('.84')>3*(1-p0)**2
assert R*(1+F('.11065')/3)**3<G**3
print('sharper actual depth-four pre-seed via the .914 density first pass',float(pre))
print('actual depth-four color and uncolored jitter',float(color),float(unc))

