#!/usr/bin/env python3
"""Exact certificates for Wilf's inequality at bounded conductor depth.

Run with Python 3. All inequalities use rationals, no third-party packages.
"""
from collections import Counter
from fractions import Fraction as F

ZERO, ONE = F(0), F(1)
R3, R4 = F(457, 500), F(907, 1000)
K0, C4 = F(309, 100), F(10247, 2500)
PI_LO, PI_HI = F(333, 106), F(355, 113)


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def four_moments():
    table = (
        (3, R3, ".835", ".579", ".7915", ".47615", ".44141", ".96592", "1", 12),
        (4, R4, ".872", ".663", ".834", ".5615", ".5523", ".98", ".98", 16),
    )
    for r, R, a, b, c, d, t, cp, ct, angle in table:
        c1, c3, l1, l3, delta, cos_p, cos_t = map(F, (a, b, c, d, t, cp, ct))
        lo, hi = 2 * R / PI_HI, 2 * R / PI_LO
        B = 1 - R
        require(hi < c1**r and hi/3 < c3**r, ("root upper", r))
        require(0 < l1**r < lo-B and 0 < l3**r < lo/3-B, ("root lower", r))
        require(B < delta**r, ("even moment", r))
        x = PI_HI/angle
        require(0 < x < 1, ("Taylor range", r))
        cos_lo = 1-x*x/2+x**4/24-x**6/720
        require(cos_lo > cos_p, ("cosine of smaller branch", r))
        require(cos_t == 1 if r == 3 else cos_lo > cos_t, ("cosine of larger branch", r))
        P = (1-cos_p)*(12*c1+4*c3)-12*l1-4*l3+9*delta
        T = (1-cos_t)*(7*c1+2*c3)-7*l1-2*l3+delta
        require(P < -7 and T < -6, ("strict moment contradiction", r, P, T))
        print("Rank", r, "four-moment upper bounds:", P, T)
    require(R3 < (3/K0)**3, "cubic root lower bound")
    require(R4 < (4/C4)**4, "quartic root lower bound")


def cubic_interval():
    # The three coordinates are offset parameter b, high fraction p, upper fraction u.
    # This verifier exactly bounds the inequalities (7) in the accompanying proof.
    a = F(9, 100)
    C = 3/R3
    require(F(12, 13)**2 > F(3, 4), "rho-monotonicity")
    reasons = Counter()
    visited = 0
    max_depth = 0

    def visit(blo, bhi, plo, phi, ulo, uhi, depth):
        nonlocal visited, max_depth
        visited += 1
        max_depth = max(max_depth, depth)
        if plo > uhi:
            reasons["ordering"] += 1
            return
        phi, ulo = min(phi, uhi), max(ulo, plo)
        S = 2*bhi-a
        if S <= 0:
            reasons["positive budget"] += 1
            return
        SP, SU = S*phi, S*uhi
        if SP < blo:
            reasons["high baseline"] += 1
            return
        H = SP+C*phi*(1-plo)**2
        U = SU+C*uhi**2*(1-ulo)
        J = S*(phi+uhi)+2*C*phi*(uhi-plo)*(1-ulo)
        if J < 3*blo:
            reasons["joint baseline"] += 1
            return
        lower = max(ZERO, a, blo-SP/2, (3*blo-H)/2, blo-H/4)
        upper = min(2*bhi/3, SU-blo, (U-blo)/2, S/3, (J-2*blo)/2)
        if lower > upper:
            reasons["offset interval"] += 1
            return
        require(depth < 60, ("unresolved interval", blo, bhi, plo, phi, ulo, uhi))
        widths = (bhi-blo, phi-plo, uhi-ulo)
        i = widths.index(max(widths))
        if i == 0:
            mid = (blo+bhi)/2
            visit(blo, mid, plo, phi, ulo, uhi, depth+1)
            visit(mid, bhi, plo, phi, ulo, uhi, depth+1)
        elif i == 1:
            mid = (plo+phi)/2
            visit(blo, bhi, plo, mid, ulo, uhi, depth+1)
            visit(blo, bhi, mid, phi, ulo, uhi, depth+1)
        else:
            mid = (ulo+uhi)/2
            visit(blo, bhi, plo, phi, ulo, mid, depth+1)
            visit(blo, bhi, plo, phi, mid, uhi, depth+1)

    visit(ZERO, F(1, 2), F(1, 2), ONE, F(1, 2), ONE, 0)
    require(visited == 2*sum(reasons.values())-1, "tree accounting")
    print("Cubic linked interval:", visited, "boxes; deepest", max_depth, "; unresolved 0")
    print("  leaves:", dict(sorted(reasons.items())))


def cubic_scalar():
    A = K0**3/9
    qlo, qroof = F(98, 25), F(5)
    p0, p1, p2 = F(1, 2), F(5, 6), F(17, 20)

    def r(j, q, p):
        return (q-K0)*p-(q-3)/2-j*(q+2*K0-9)/3+A*p*(1-p)*(j-p)

    def dp(j, q, p):
        return q-K0+A*(j-2*(j+1)*p+3*p*p)

    require(-p0-F(2,3)+F(49,12)*F(4,27) < 0, "R1 decreasing in k")
    require(-p0-F(4,3)+F(49,12)*F(2,5) < 0, "R2 decreasing in k")
    require(F(4,27) < F(2,5)**2, "quadratic maximum bound")
    require(p1-p0 == F(1,3), "cubic majorant")
    quad_upper = r(1, qlo, p0)+3*dp(1, qlo, p0)**2/(2*A)
    require(quad_upper < 0, ("cubic first polynomial", quad_upper))
    require(dp(1, qroof, p1) > 0 and r(1, qroof, p2) < 0, "cubic middle polynomial")
    require(dp(2, qlo, p2) < 0 and r(2, qlo, p2) < 0, "cubic last polynomial")
    print("Cubic scalar polynomial bounds: passed")


def quartic_interval():
    qlo, qhi = F(429,100), F(87,20)
    require(4+3*(C4-4) > qlo, "quartic entry into final strip")
    require(qhi-C4 == F(2512,10000), "quartic height roof")
    require(4*(qhi-C4)/C4 < F(2,3), "quartic slope")
    require(1-2*(qhi-4) > 0, "quartic positive cutoff")
    require(2*C4-qhi-1 > 0, "quartic endpoint monotonicity")
    for q in (qlo,qhi):
        P = 2*q*q-(9+5*C4/3)*q+35*C4/3-C4*C4
        require(P < 0, ("quartic endpoint", q, P))
        print("Quartic endpoint", q, "upper bound:", P)


if __name__ == "__main__":
    four_moments()
    cubic_interval()
    cubic_scalar()
    quartic_interval()
    print("All exact bounded-depth certificates passed.")

