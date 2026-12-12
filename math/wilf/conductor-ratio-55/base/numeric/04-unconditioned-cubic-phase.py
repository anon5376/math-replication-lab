from fractions import Fraction as F
R=F('.914'); B=1-R+F(1,10**7)
E=10**150; eta=F(1,10**24); m0=F(E**3,40)
pl,pu=F(333,106),F(355,113); A_l,A_h=2*R/pu,2*R/pl
assert 16/m0<eta and 5*eta<F(1,10**7)
assert A_l/3>B and F('.835')**3>A_h and F('.579')**3>A_h/3
assert F('.7915')**3<A_l-B and F('.47615')**3<A_l/3-B and F('.44141')**3>B
assert F('2.44948')**2<6 and F('1.41421')**2<2
assert (F('2.44948')+F('1.41421'))/4>F('.96592')
assert (1-F('.96592'))*(12*F('.835')+4*F('.579'))-12*F('.7915')-4*F('.47615')+9*F('.44141')<-7
assert -7*F('.7915')-2*F('.47615')+F('.44141')<-6 and 25*27>256
assert R<(3/F('3.091'))**3
# L0>e at cubic m>e^3/40; step 1 uses L0>e^3 for m>e^5/1000.
assert (F(2,40)*10**100)>1 and (F(2,1000)*10**120)>1
assert (F(31,6)-5)/1==F(1,6) and (6-F(31,6))/5==F(1,6)
assert (F(7,11)-3*eta)*F('.99')-F('.01')>F('.61')
assert F('.01')+3*eta<F('.11')**2 and F('.555')<F('.61')
assert 6*eta/(1-eta)<1 and (1-eta)**2/(1+2*eta)**2>F('.999')
assert (1-eta)*F('.999')>F('.99')
assert (4/F('4.1369'))**4>F('.874')+2*eta
assert 2*eta+2/(F(2,243)*(10**120)**4)<F(1,10**18)
print('finite cubic phase, direct carry and strip normalization support: PASS')
