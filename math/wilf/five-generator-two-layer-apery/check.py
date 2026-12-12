#!/usr/bin/env python3
"""Optional exact checks for the two-layer theorem. No external data."""
from heapq import heappush, heappop
from itertools import product
from hashlib import sha256
from math import gcd
import json

assert __debug__, "Run without -O"


def counts():
    # Score in half-m units. Include a spare j=3 row and the equality edge.
    out = []
    for i in (0,1):
        triples = list(product(range(4),range(4),range(15)))
        def score(t):
            j,l,k = t
            return 17*i+20*j+16*l+4*k
        assert 20*4 > 56 and 16*4 > 56 and 4*15 > 56
        small = [t for t in triples if score(t)<56]
        assert small == [t for t in triples if 5*t[0]+4*t[1]+t[2] <= (13,9)[i]]
        out.append([sum(t[0]==j for t in small) for j in range(4)])
        assert any(score(t)==56 for t in triples) == (i==0)
    assert out == [[32,15,4,0],[18,6,0,0]]
    return out


def minimal(ds):
    # Ascending unbounded sums, independent of the residue algorithm.
    if len(ds)!=len(set(ds)) or gcd(*ds)!=1:
        return False
    hits = bytearray(max(ds)+1)
    hits[0] = 1
    for d in sorted(ds):
        if hits[d]:
            return False
        for v in range(d,len(hits)):
            hits[v] |= hits[v-d]
    return True


def check(m,a,b,foil=False):
    assert m>75 and m%2==0
    P,U = 8*m+8,17*m//2+4
    atoms = (U,P,a,b)
    assert 2*U==P+9*m and a>=2*m and (foil or b>=10*m)
    assert minimal((m,*atoms))
    # Original lexicographic shortest paths, not reduced or clipped rays.
    D = [None]*m
    Q = [(0,0,0,0,0)]
    while Q:
        t = heappop(Q)
        r = t[0]%m
        if D[r] is not None:
            continue
        D[r] = t
        for axis,d in enumerate(atoms,1):
            if D[(r+d)%m] is None:
                nxt = list(t)
                nxt[0] += d
                nxt[axis] += 1
                heappush(Q,tuple(nxt))
    # Independent Bellman inequalities, exact physical words and all subwords.
    for r,t in enumerate(D):
        h = t[0]
        assert h%m==r and h==sum(d*k for d,k in zip(atoms,t[1:])) and t[1]<=1
        for axis,d in enumerate(atoms,1):
            nxt = list(t)
            nxt[0] += d
            nxt[axis] += 1
            assert D[(r+d)%m]<=tuple(nxt)
            if t[axis]:
                sub = list(t)
                sub[0] -= d
                sub[axis] -= 1
                assert D[(r-d)%m]==tuple(sub)
    H,S = max(t[0] for t in D),sum(t[0] for t in D)
    c = H-m+1
    g,rem = divmod(2*S-m*(m-1),2*m)
    W = 4*c-5*g
    assert rem==0 and 2*sum(t[1] for t in D)<=m
    assert all(sum(d*t[j] for t in D)<=m*H-S for j,d in enumerate(atoms[1:],2))
    assert 16*W>=4*H-109*m-16
    if not foil:
        assert H>=28*m and 16*W>=3*m-16>0
    return [m,H,c,g,W]


def signed(sign,E,R,s,T):
    n = 2+(sign*E-2)%3
    A = R*s+sign*E
    x,rem = divmod(A+sign*s-4*n,12)
    assert sign in (-1,1) and E%2==1 and E>=1 and R>0 and s>0
    assert R%2==0 and (R+sign)%3==0 and (A+sign*s)%8==4
    assert not rem and x>=1 and 0<=T<8*x and T%2==0
    assert A%2 and A>=(21 if sign<0 else 15) and (n+x)%2
    B,u = 8*A+1,(17*A+1)//2
    a = n*B+T*A+3*x
    b = 5*a-8*x
    assert a%2 and b==5*n*B+5*T*A+7*x and b>80*A
    assert minimal((4*A,4*B,4*u,a,b,(a+b)//2))
    return [sign*E,R,s,n,x,T,*check(8*A,a,b)]


def run():
    census = counts()
    boundary = check(76,153,766)
    # gcd one does not suffice for minimality; 765 = 5*153.
    assert gcd(76,616,650,153,765)==1 and not minimal((76,616,650,153,765))
    # Without the b price floor the head claim need not hold; Wilf still does.
    foil = check(76,153,161,True)
    assert foil[1]==1747<28*76 and foil[-1]>0
    rows = []
    for sign,E in product((-1,1),range(1,26,2)):
        R = 4 if sign<0 else 2
        n = 2+(sign*E-2)%3
        s = next(s for s in range(1,101,2)
                 if ((R+sign)*s+sign*E)%8==4 and (R+sign)*s+sign*E>=4*n+12)
        x = ((R+sign)*s+sign*E-4*n)//12
        for T in (0,8*x-2):
            rows.append(signed(sign,E,R,s,T))
    late = signed(-1,23,4,801,0)
    assert late[-5:]==[25448,33008020,32982573,16835554,47752522]
    rows.append(late)
    assert min(r[6] for r in rows)==120
    print(json.dumps({
        "counts_by_i_then_j":census,
        "control_columns":"m,H,c,g,W",
        "least_permitted_even_m_control":boundary,
        "head_foil_outside_b_floor":foil,
        "signed_columns":"signed_E,R,s,n,x,T,m,H,c,g,W",
        "signed_controls":len(rows),
        "signed_residues":sum(r[6] for r in rows),
        "least_W_among_signed_controls":min(rows,key=lambda r:r[-1]),
        "wide_control":late,
        "signed_rows_sha256":sha256(json.dumps(rows,separators=(',',':')).encode()).hexdigest()
    },indent=2))


if __name__=='__main__':
    run()
