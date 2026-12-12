#!/usr/bin/env python3
"""Exact independent verification of named Wilf e=5 search slabs.
Python 3.10+, standard library only. No I/O except stdout. Do not use -O.
python3 verify.py F1 F2
python3 verify.py F3
python3 verify.py finalists
"""
import itertools
import math
import sys


EXPECTED = {
    'F1': [(27405, 16190, 991), (31465, 21931, 1703), (35960, 29674, 1936),
           (40920, 35374, 2762), (46376, 44100, 3328), (52360, 48347, 5526)],
    'F2': [(219240, 163726, 29757), (251720, 191426, 50168),
           (287680, 231952, 57721), (327360, 259920, 81045),
           (371008, 307212, 86487), (418880, 336278, 133981)],
    'F3': [(151242, 149496, 74401), (167840, 166612, 94625),
           (214364, 213741, 125184), (238540, 238196, 152054),
           (298202, 298008, 188154), (318270, 318183, 224652)],
}
TOTALS = {'F1': (234486, 6116, 32754, 195616, 16246),
          'F2': (1875888, 354396, 30978, 1490514, 439159),
          'F3': (1388458, 0, 4222, 1384236, 859070)}
FINALISTS = {
    (35,39,42,44,69): (146,103,43,69),
    (34,37,39,42,93): (144,105,39,51),
    (36,37,50,51,105): (172,127,45,53),
    (36,65,66,71,106): (296,202,94,174),
    (31,32,44,45,130): (150,109,41,55),
    (36,65,67,70,256): (300,211,89,145),
    (89,121,151,156,612): (989,658,331,666),
    (185,202,213,232,290): (1619,1072,547,1116),
}


def membership(A, check_primitives=True):
    """Return exact membership bitset containing every gap and m terminal ones."""
    m = A[0]
    if math.gcd(*A) != 1:
        return None
    # A simple path to every residue uses at most m-1 non-m edges.
    hard = (m-1)*A[-1]
    H = min(hard, max(12*m-1, A[-1]))
    while True:
        mask = (1 << (H+1))-1
        bits = ((1 << ((H//m+1)*m))-1)//((1 << m)-1)
        for a in A[1:]:
            if check_primitives and ((bits >> a) & 1):
                return None
            # Binary powers exhaust all nonnegative coefficients up to H//a.
            s = a
            while s <= H:
                bits |= (bits << s) & mask
                s *= 2
        if bits >> (H-m+1) == (1 << m)-1:
            return bits, H
        if H == hard:
            raise AssertionError(('conductor window bound', A, H))
        H = min(hard, 2*H+1)


def values(A):
    out = membership(A)
    if out is None:
        return None
    bits, H = out
    gaps = ((1 << (H+1))-1)^bits
    c = gaps.bit_length()
    g = gaps.bit_count()
    n = c-g
    return c,g,n,len(A)*n-c


def apery(A):
    bits, H = membership(A, check_primitives=False)
    m = A[0]
    w = tuple(next(x for x in range(r,H+1,m) if (bits >> x)&1) for r in range(m))
    if any(w[(r+a)%m] > x+a for r,x in enumerate(w) for a in A[1:]):
        raise AssertionError(('Apéry potentials', A, w))
    return w


def proposals(mode, m):
    if mode == 'F1':
        for R in itertools.combinations(range(1,m),4):
            yield (m, *(m+r for r in R))
    elif mode == 'F2':
        for R in itertools.combinations(range(1,m),4):
            for i, r in enumerate(R):
                B = (m, *(m+s for j,s in enumerate(R) if i!=j))
                yield (*B, 2*m+r)
                yield (*B, 3*m+r)
    elif mode == 'F3':
        for R in itertools.combinations(range(1,m),3):
            B = (m, *(m+r for r in R))
            if math.gcd(*B) != 1:
                continue
            w = apery(B)
            for s in range(1,m):
                if s not in R:
                    for k in range(4,(w[s]-s)//m):
                        yield (*B, k*m+s)
    else:
        raise ValueError(mode)


def better(candidate, old, by_ratio):
    if old is None:
        return True
    A,(c,g,n,W) = candidate
    B,(d,g0,n0,V) = old
    R = W*d-V*c
    if by_ratio:
        return (R,W-V,A) < (0,0,B)
    return (W-V,R,A) < (0,0,B)


def run(mode):
    raw = ratio = deep_ratio = None
    totals = [0]*5
    for m, expected in zip(range(31,37),EXPECTED[mode]):
        seen = invalid = outside = ok = deep = 0
        for A in proposals(mode, m):
            seen += 1
            x = values(A)
            if x is None:
                invalid += 1
                continue
            c,g,n,W = x
            if W < 0:
                raise AssertionError(('actual counterexample', A, x, apery(A)))
            if W == 0:
                print('actual equality:', A, x, flush=True)
            C = c+m-1
            if not (c > 4*m and g > (120 if c%m==0 else 100) and C < 1250*m):
                outside += 1
                continue
            ok += 1
            z = A,x
            if better(z,raw,False):
                raw = z
            if better(z,ratio,True):
                ratio = z
            if c > 8*m:
                deep += 1
                if better(z,deep_ratio,True):
                    deep_ratio = z
        assert (seen,ok,deep)==expected, (mode,m,(seen,ok,deep),expected)
        row = (seen,invalid,outside,ok,deep)
        totals = [x+y for x,y in zip(totals,row)]
        print(mode,m,*row,flush=True)
    assert tuple(totals)==TOTALS[mode], (mode,totals)
    assert raw[1][3] == {'F1':69,'F2':51,'F3':55}[mode]
    assert ratio[1] == FINALISTS[{'F1':(35,39,42,44,69),'F2':(36,37,50,51,105),
                                 'F3':(31,32,44,45,130)}[mode]]
    if mode in ('F2','F3'):
        assert deep_ratio[1] == FINALISTS[{'F2':(36,65,66,71,106),
                                          'F3':(36,65,67,70,256)}[mode]]
    print(mode,'total',*totals, 'raw',raw, 'ratio',ratio, 'deep ratio',deep_ratio,flush=True)


def verify_finalists():
    for A, expect in FINALISTS.items():
        assert values(A) == expect, (A,expect)
        m=A[0]
        w=apery(A)
        assert max(w)-m+1==expect[0], (A,w)
        assert (sum(w)-m*(m-1)//2)//m==expect[1], (A,w)
        print(A,expect,'Apéry',w,flush=True)



def runF6():
    m = 31
    coarse = visited = eligible = deep = 0
    raw = ratio = deep_ratio = deep_raw = None
    for a,b in itertools.combinations(range(1,m),2):
        B = (m,m+a,m+b)
        w = apery(B)
        rs = [r for r in range(1,m) if r not in (a,b)]
        cap = {r:(w[r]-r)//m for r in rs}
        counts = [max(0,cap[r]-2) for r in rs]
        coarse += (sum(counts)**2-sum(h*h for h in counts))//2
        for r in rs:
            for k in range(2,cap[r]):
                X = k*m+r
                base = (*B,X)
                ww = apery(base)
                for s in rs:
                    if s==r:
                        continue
                    lo = max(2,(X-s)//m+1)
                    hi = (ww[s]-s)//m
                    for j in range(lo,hi):
                        A = (*base,j*m+s)
                        x = values(A)
                        assert x is not None, ('malformed primitive', A)
                        c,g,n,W = x
                        visited += 1
                        assert W >= 0, ('actual counterexample',A,x,apery(A))
                        if W == 0:
                            print('actual equality',A,x,flush=True)
                        if not (c>4*m and g>(120 if c%m==0 else 100) and c+m-1<1250*m):
                            continue
                        z = A,x
                        eligible += 1
                        if better(z,raw,False):
                            raw = z
                        if better(z,ratio,True):
                            ratio = z
                        if c>8*m:
                            deep += 1
                            if better(z,deep_ratio,True):
                                deep_ratio = z
                            if better(z,deep_raw,False):
                                deep_raw = z
    assert coarse==6283556, coarse
    print('F6 m31',coarse,visited,eligible,deep, 'raw',raw,'ratio',ratio,
          'deep_raw',deep_raw,'deep_ratio',deep_ratio,flush=True)
    for A,x in dict.fromkeys((raw,ratio,deep_raw,deep_ratio)):
        print(A,x,'Apery',apery(A),flush=True)


if __name__ == '__main__':
    runF6()
