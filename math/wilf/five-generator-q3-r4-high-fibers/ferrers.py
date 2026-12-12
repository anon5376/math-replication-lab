#!/usr/bin/env python3
"""Independent q3/R4 tail audit via unrestricted Ferrers diagrams."""
from fractions import Fraction as F
from functools import lru_cache
def ferrers(n,m=12):
    if not n: yield ()
    for k in range(min(m,n),0,-1):
        for a in ferrers(n-k,k):yield (k,)+a
@lru_cache(None)
def shape(A):
    return [(i,j) for j,z in enumerate(A) for i in range(z)]
@lru_cache(None)
def cnt(A):
    return tuple(sum((i+j)%3==k for i,j in shape(A)) for k in range(3))
A=sorted([x for n in range(1,13) for x in ferrers(n) if max(cnt(x))<=4])
def cover(i=0,left=(4,4,4),k=4):
    if not any(left):yield (); return
    if not k:return
    for j in range(i,len(A)):
        b=tuple(r-s for r,s in zip(left,cnt(A[j])))
        if min(b)>=0:
            for p in cover(j,b,k-1):yield (A[j],)+p
P=list(cover())
def score(p,z):
    y=0
    for a in p:
        v=[i+z*j for i,j in shape(a)]
        y+=2*len(v)*max(v)-3*sum(v)
    return y
def cuts(p):
    return sorted({F(1)}|{F(i-a,b-j) for x in p for i,j in shape(x) for a,b in shape(x) if j<b and i-a>=b-j})

def audit():
    # No high generator orders, residues or shortest-path code are used.
    # An unordered family of Ferrers diagrams with exactly four cells per
    # total-degree class modulo 3 includes each actual group.
    assert len(A)==232 and len(P)==349 and len(set(P))==len(P)
    assert all(sum(sum(a) for a in p)==12 and len(p)<=4 for p in P)
    endpoint=None; nt=0; dm=[];t0=[];ts=[]
    for p in P:
        for z in cuts(p):
            assert 1<=z<=11
            b=score(p,z)
            assert b>=4
            nt+=1
            if endpoint is None or b<endpoint:endpoint=b
        # At z>=12 all active slopes are fixed.
        dm.append(score(p,13)-score(p,12))
        h0=sum(i+12*j for x in p for i,j in shape(x))
        slope=sum(j for x in p for i,j in shape(x))
        t0.append(9*score(p,12)+24*12-5*h0)
        ts.append(9*dm[-1]+24-5*slope)
    assert min(dm)>=0 and min(t0)*13>=3024 and min(ts)>=0
    print('shapes',len(A),'multisets',len(P),'endpoints',nt,'least_D',endpoint)
    print('D_tail_slope',min(dm),'mixed_at_12',min(t0),'mixed_slope',min(ts))
if __name__=='__main__':
    if not __debug__: raise RuntimeError("use Python without -O")
    audit()

