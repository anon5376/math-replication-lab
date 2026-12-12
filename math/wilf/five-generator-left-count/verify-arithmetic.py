from fractions import Fraction
from math import comb

# Three-coordinate downset: number of words binned by total degree.
words = [(x, y, z) for x in range(17)
         for y in range(17 - x) for z in range(17 - x - y)]
low = [v for v in words if sum(v) <= 15]
high = [v for v in words if sum(v) == 16]
late = [v for v in high if sum((i+1)*x for i,x in enumerate(v)) > 44]
assert len(low) == comb(18, 3) == 816
assert len(high) == comb(18, 2) == 153
assert late == [(0,0,16),(0,1,15),(0,2,14),(0,3,13),(1,0,15),(1,1,14)]
assert len(low) + len(high) - len(late) == 963
assert comb(8, 2) < 31-2
assert comb(12, 2) < 69-2

# Verify the boundary and monotone-forward-difference signs of the polynomials.
for m,a,b,c in [(31,2,-55,-15),(31,1,-15,-10),(69,2950,-119536,-297080)]:
    assert a*m*m+b*m+c > 0
    assert a > 0 and a*(2*m+1)+b > 0
assert Fraction(240,965-5) < 1
assert 16*965+44 < 17*(965+1)

record = Fraction(609,2122)
assert 5*Fraction(31-4,2*31)-1 == Fraction(73,62) > record
assert Fraction(5,3)*Fraction(29,31)*Fraction(5,6)-1 > record
assert 2417*31 > 21220
print('Exact arithmetic: 816 + 147 = 963; conductor, multiplicity, and record gates verified.')
