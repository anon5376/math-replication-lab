#!/usr/bin/env python3
"""Exact q3/R4 proof. Python 3.9+; no external data, floating point, or additional packages."""
import json
from heapq import heappush, heappop
from collections import Counter
from fractions import Fraction as Q
from math import gcd
from functools import lru_cache
U=(1,5,7,11)
R=sorted(set(min((i*t%12,j*t%12) for t in U) for i in range(12) for j in range(12) if i%3 and i%3==j%3 and i!=j and gcd(12,i,j)==1))

@lru_cache(None)
def raw(k,e):
    return tuple(tuple((i,j) for i in range(12//gcd(k,12)) for j in range(12//gcd(e,12)) if (i*k+j*e)%12==r) for r in range(12))

def words(k,e,u,v):
    return tuple(min((u*i+v*j,i,j) for i,j in row)[1:] for row in raw(k,e))

@lru_cache(None)
def tiles(w):
    pred=[sum(1<<l for l,(a,b) in enumerate(w) if a<=i and b<=j) for i,j in w]
    assert all(bin(m).count('1')==(1+i)*(1+j) for m,(i,j) in zip(pred,w))
    # Each ideal is the union of principal ideals of its elements.
    subsets={0}
    for p in pred:
        subsets.update([x|p for x in subsets])
    L=[[(x,((x<<j)|(x>>(12-j)))&4095) for x in subsets] for j in [0,3,6,9]]
    ans=set()
    def go(j,b,a):
        if j==4:
            if b==4095: ans.add(tuple(sorted(a)))
            return
        # At least one slice is nonempty: translate its start to 0.
        for x,m in L[j]:
            if not b&m and (x or j):
                go(j+1,b|m,a+([x] if x else []))
    go(0,0,[])
    assert ans
    return tuple(sorted(ans))

@lru_cache(None)
def classes(w):
    fs={x:tuple(w[i] for i in range(12) if x>>i&1) for A in tiles(w) for x in A}
    cover=[]
    for a in tiles(w):
        T=[fs[x] for x in a]
        Hx=sum(i for f in T for i,j in f)
        Hy=sum(j for f in T for i,j in f)
        cover.append((Hx,Hy,tuple((len(f),f) for f in T)))
    return tuple(cover)

def costs(w,u,v):
    out=[]
    for a,b,fs in classes(w):
        H=a*u+b*v
        M=sum(n*max(i*u+j*v for i,j in f) for n,f in fs)
        out.append((2*M-3*H,H))
    return out

def breaks(k,e):
    # distinct cost forms from all individual high words; cuts also handle maxima
    allw=sum(raw(k,e),())
    return sorted({Q(1)}|{Q(i-a,b-j) for i,j in allw for a,b in allw if b>j and (i-a)>=b-j})


# For all prices, D=2*(sum of maxima, repeated)-3*(sum of high costs).
# D/12 measures 2M-3H for one 12-point group. Units: divide prices by g.
# D>=4u suffices as soon as u>=63. On [12,infinity), use C>=v
# with weight 3/4 on this bound and 1/4 on (2C-5H)/3.
def analytic(k,e):
    xs=breaks(k,e)
    cuts=sorted(set(xs+[Q(12)]))
    count=0;least=None;pieces=0; tiecount=0
    for a,b in zip(cuts,cuts[1:]):
        x=(a+b)/2
        w=words(k,e,x.denominator,x.numerator)
        count+=len(tiles(w))
        pieces+=1
        for t in (a,b):
            u,v=t.denominator,t.numerator
            d=min(p for p,h in costs(w,u,v))
            assert d>=4*u
            least=Q(d,u) if least is None else min(least,Q(d,u))
    # Literal tie rule checked separately at EVERY cut.
    for x in cuts:
        u,v=x.denominator,x.numerator
        w=words(k,e,u,v)
        assert min(p for p,h in costs(w,u,v))>=4*u
        tiecount+=len(tiles(w))
    w=words(k,e,1,13)
    at=costs(w,1,12); nx=costs(w,1,13)
    dmin=min(d for d,h in at)
    ds=min(d1-d for (d,h),(d1,h1) in zip(at,nx))
    dual0=min(9*d+24*12-5*h for d,h in at)
    duals=min(9*(d1-d)+24-5*(h1-h) for (d,h),(d1,h1) in zip(at,nx))
    assert dmin>=4 and ds>=0 and 13*dual0>=4*756 and duals>=0
    return dict(intervals=pieces,interval_tiles=count,cut_tiles=tiecount,
                min_D_per_u=str(least),tail_at_12=[dmin,dual0],tail_slopes=[ds,duals])

def covers(P,c):
    # All groups must use ONE feasible weight t in [0,1].
    lo=Q(0); hi=Q(1)
    for D,H in P:
        a,b=3*D-756,24*c-5*H-756
        if a<0 and b<0:return False
        if a<0:hi=min(hi,Q(b,b-a))
        if b<0:lo=max(lo,Q(-b,a-b))
        if lo>hi:return False
    return True

def price_goal(P,v):
    # Only exact inequalities at the returned c matter. Monotonicity in c
    # allows binary search. 10000 is checked here, not assumed.
    lo=v-1;hi=10000
    assert covers(P,hi)
    while hi-lo>1:
        c=(hi+lo)//2
        if covers(P,c):hi=c
        else:lo=c
    assert covers(P,hi)
    return hi

def count_small(g,a,b,u,v,w,need):
    # True certifies C/g >= need via insufficient words STRICTLY BELOW it.
    B=u*g;E=v*g
    for r in range(3):
        n=0
        for i,j in w[r::3]:
            z=need*g-1-i*B-j*E
            while z>=0:
                n+=z//a+1
                z-=b
                if n>=4*g:break
            if n>=4*g:break
        if n<4*g:return True
    return False

def trueC(m,a,b,B,E):
    dist=[10**15]*m
    dist[0]=0
    h=[(0,0)]
    while h:
        w,r=heappop(h)
        if w!=dist[r]:continue
        for x in (a,b,B,E):
            y=w+x; z=y%m
            if y<dist[z]:
                dist[z]=y
                heappush(h,(y,z))
    assert max(dist)<10**15
    return dist


def verify():
    proof={}
    for k,e in R:
        proof[str((k,e))]=dict(analytic=analytic(k,e),stats=Counter(),worst=None)
    assert R==[(1,4),(1,7),(1,10),(2,5),(4,1)]
    for u in range(13,63):
        if u%3==0:continue
        for v in range(u+3,12*u,3):
            if gcd(u,v,12)>1 or (u-v)%12==0:continue
            k,e=u%12,v%12
            role=min((u*t%12,v*t%12) for t in U)
            # If B has order 12, E>=role[1]*B implies E=role[1]*B + q*m.
            if gcd(u,12)==1 and v>=u*role[1]:continue
            state=proof[str(role)]
            s=state['stats'];s['prices']+=1
            w=words(k,e,u,v); P=costs(w,u,v)
            if min(d for d,h in P)>=252:
                s['pure_D']+=1
                continue
            need=price_goal(P,v)
            if need==v:
                s['E_floor']+=1
                continue
            # Widths g>=31: as each cheap price exceeds 12g, a common
            # upper count at prices 12g,12g is independent of g.
            assert count_small(31,372,372,u,v,w,need),(u,v,need)
            s['width_count']+=1
            for g in range(1,31):
                if g%3==0: continue
                m=12*g; B=u*g; E=v*g
                s['small_width_tuples']+=1
                if count_small(g,m,m,u,v,w,need):
                    s['small_width_count']+=1
                    continue
                s['residual_width']+=1
                for a in range(m+3,B-3,3):
                    # First possible b=a+3. Later a and b only lower counts.
                    if count_small(g,a,a+3,u,v,w,need):break
                    for b in range(a+3,B,3):
                        if count_small(g,a,b,u,v,w,need):break
                        if gcd(m,a,b)!=3:continue
                        s['literal']+=1
                        d=trueC(m,a,b,B,E); C=max(d);S=sum(d)
                        assert 4*m*C-5*S>=21*g*m,(m,a,b,B,E,C,S)
                        x=Q(4*m*C-5*S,m*g)
                        if state['worst'] is None or x<Q(state['worst']['scaled_score']):
                            state['worst']={'generators':[m,a,b,B,E],'C':C,'sum':S,
                                            'scaled_score':str(x)}
    totals=sum((v['stats'] for v in proof.values()),Counter())
    assert totals['prices']==totals['pure_D']+totals['E_floor']+totals['width_count']
    assert totals['small_width_tuples']==totals['small_width_count']+totals['residual_width']
    return {'roles':proof,'totals':totals,'unresolved':0}

if __name__=='__main__':
    if not __debug__: raise RuntimeError("run without -O")
    print(json.dumps(verify(),indent=2,sort_keys=True))

