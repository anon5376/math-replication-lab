#!/usr/bin/env python3
"""Second finite proof. Expect ferrers.py in this same directory."""
from pathlib import Path
import runpy
from collections import Counter
from itertools import permutations
from math import gcd as G
from fractions import Fraction as F
from functools import lru_cache
ferr=runpy.run_path(str(Path(__file__).with_name("ferrers.py")))
A,P,shape=ferr['A'],ferr['P'],ferr['shape']

def high(u,v):
    # Bellman optimal words of length at most t; 11 steps suffice.
    d=[(10**12,0,0)]*12
    d[0]=(0,0,0)
    for _ in range(11):
        prev=d
        d=[min(prev[i],(prev[(i-u)%12][0]+u,prev[(i-u)%12][1]+1,prev[(i-u)%12][2]),(prev[(i-v)%12][0]+v,prev[(i-v)%12][1],prev[(i-v)%12][2]+1)) for i in range(12)]
    assert all(x==i*u+j*v and x%12==s for s,(x,i,j) in enumerate(d))
    return d

@lru_cache(None)
def admissible(k,e,allowed):
    # All 349 multisets checked by explicit permutations; no masks or unit roles.
    allowed=set(allowed)
    trial={x:[(k*i+e*j)%12 for i,j in shape(x)] for x in A if allowed.issuperset(shape(x))}
    subsets=[]
    for p in P:
        if not all(x in trial for x in p):continue
        for shifts in permutations((0,3,6,9),len(p)):
            if len({(z+r)%12 for x,z in zip(p,shifts) for r in trial[x]})==12:
                subsets.append(p)
                break
    assert subsets
    return subsets

def penalty(u,v,W):
    ok=admissible(u%12,v%12,tuple((i,j) for x,i,j in W))
    table={}
    for p in ok:
        for x in p:
            if x in table:continue
            h=[i*u+j*v for i,j in shape(x)]
            table[x]=2*len(h)*max(h)-3*sum(h),sum(h)
    return [(sum(table[x][0]for x in p),sum(table[x][1] for x in p)) for p in ok]

def reachable(sc,c):
    # x=t/(1-t) >= 0; test x*(756-3D) <= 24c-756-5H, with
    # cross-products of integers. The pure D case is already removed.
    l1,l2=0,1; h1,h2=1,0
    for D,H in sc:
        a=24*c-756-5*H
        b=756-3*D
        if b>0 and a*h2<h1*b: h1,h2=a,b
        if b==0 and a<0:return False
        if b<0 and -a*l2>l1*(-b): l1,l2=-a,-b
    return l1*h2<=h1*l2
def need(v,sc):
    c=v
    while not reachable(sc,c):
        c+=1
        assert c<10000
    return c

def pairlist():
    for u in range(13,63):
        for v in range(u+1,12*u):
            if not (u%3==v%3!=0 and (u-v)%12 and G(u,v,12)==1):continue
            if any(j*u<=v and (j*u-v)%12==0 for j in range(1,13)):continue
            yield u,v

def cheapcount(W,g,a,b,c):
    # Count by cheap-x rows, the other orientation from the main check.
    for r in range(3):
        tot=0
        for h,i,j in W[r::3]:
            cap=(c-h)*g-1
            for w in range(cap,-1,-a):
                tot+=1+w//b
            if tot>=4*g: break
        if tot<4*g:return False
    return True

def apery(m,a,b,B,E):
    # Positive min-plus closure along each generator cycle in two scans.
    d=[10**10]*m
    d[0]=0
    for step in (E,B,b,a):
        z=G(step,m);r=step%m
        for i in range(z):
            t=i
            for _ in range(2*m//z):
                q=t+r
                if q>=m:q-=m
                if d[q]>d[t]+step:d[q]=d[t]+step
                t=q
    assert all(x%m==r and x<10**10 for r,x in enumerate(d))
    return d

def main():
    stats=Counter()
    worst=F(10000)
    ex=None
    for u,v in pairlist():
        W=high(u,v)
        sc=penalty(u,v,W)
        stats['prices']+=1
        if min(d for d,h in sc)>=252:
            stats['pure_D']+=1
            continue
        c=need(v,sc)
        if c==v:
            stats['E_floor']+=1
            continue
        stats['width_count']+=1
        # Closed count, not an evaluation at g=31.
        lim=min(sum((q+1)*(q+2)//2 for x,i,j in W[r::3]
                    if (q:=(c-1-x)//12)>=0) for r in range(3))//4
        assert lim<31
        stats['max_remaining_g']=max(stats['max_remaining_g'],lim)
        for g in range(1,lim+1):
            if not g%3:continue
            stats['residual_width']+=1
            m=12*g;B=u*g;E=v*g
            for a in range(m+3,B,3):
                if not cheapcount(W,g,a,a+3,c):break
                for b in range(a+3,B,3):
                    if not cheapcount(W,g,a,b,c):break
                    if G(m,a,b)!=3:continue
                    d=apery(m,a,b,B,E)
                    stats['literal']+=1
                    value=F(4*max(d)*m-5*sum(d),m*g)
                    assert value>=21
                    if value<worst:worst=value;ex=m,a,b,B,E
    print(dict(sorted(stats.items())))
    print('least score',worst,'at',ex)
    assert stats['prices']==2100 and stats['pure_D']==1867 and stats['E_floor']==76
    assert stats['width_count']==157 and stats['residual_width']==1473
    assert stats['literal']==143117 and worst==F(251,4)
if __name__=='__main__':
    if not __debug__:raise RuntimeError("use Python without -O")
    main()

