"""Rational same-clock cubic outer model. No optimization dependencies."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import combinations_with_replacement as comb,product
from math import factorial,prod
from functools import lru_cache
ROOT=((F(109,20),F(5551,1000)),(F(11,20),F(1)),(F(0),F(1)))
CUT=(F(1),F(7,4),F(2),F(29,5))
ETA=F(1,500)
TIME=F(1,10**9)
CAP=F(39)
assert 6*(ROOT[0][1]/3)**3 < CAP*(1-ETA)**2
assert F(62,11)*(1-ETA)>ROOT[0][1]
def keep(l,r,A,B): # A*u+B>=0
    if A>0:l=max(l,-B/A)
    elif A<0:r=min(r,-B/A)
    elif B<0:return
    if l<=r:return (l,r)
def clock_support(ql,qr,Ws,hs):
    """All closed u in [0,1] where the relaxed real triple fits some Q in [ql,qr]."""
    cuts={F(0),F(1)}
    for (w,v),h in zip(Ws,hs):
        cuts.update(x for x in (w+1-h,w-h,v+1-h,v-h) if 0<x<1)
    cuts=sorted(cuts); good=[]
    for l,r in zip(cuts,cuts[1:]):
        t=(l+r)/2
        L=[(1,F(h-1)) if t+h-1>w else (0,w) for (w,v),h in zip(Ws,hs)]
        H=[(1,F(h)) if t+h<v else (0,v) for (w,v),h in zip(Ws,hs)]
        req=[(a-c,b-d) for (a,b),(c,d) in zip(H,L)]
        # sum(L)<=qr+u; sum(H)>=ql+u; the continuous sum intervals then meet.
        req += [(1-sum(a for a,b in L),qr-sum(b for a,b in L)),
                (sum(a for a,b in H)-1,sum(b for a,b in H)-ql)]
        g=(l,r)
        for a,b in req:
            g=keep(*g,a,b)
            if g is None:break
        if g is not None:
            if good and g[0]<=good[-1][1]:good[-1]=(good[-1][0],g[1])
            else:good.append(g)
    return good
@lru_cache(maxsize=4096)
def build_support(ql,qr):
    wt=list(zip(CUT,CUT[1:]))
    tasks=[];cuts={F(0),F(1)}
    for ty in comb(range(3),3):
        for hs in product(*(range(1,5) if j<2 else range(2,5) for j in ty)):
            if any(ty[j]==ty[j+1] and hs[j]>hs[j+1] for j in range(2)):continue
            w=clock_support(ql,qr,[wt[i] for i in ty],hs)
            if not w:continue
            E=Counter((*ty[:j],*ty[j+1:],h,t) for j,(t,h) in enumerate(zip(ty,hs)))
            tasks.append((ty,hs,tuple(w),tuple(sorted(E.items()))))
            cuts.update(v for w0 in w for v in w0)
    c=sorted(cuts)
    slots=[(x,x) for x in c[:-1]]+list(zip(c,c[1:]))
    L=[]
    for ty,hs,w,E in tasks:
        for j,(l,r) in enumerate(slots):
            if l==r:
                if not any(a<=l<=b for a,b in w):continue
            elif not any(a<r and l<b and a<b for a,b in w):continue
            L.append((ty,hs,j,E))
    return tuple(slots),tuple(L)
def model(box):
    (ql,qr),(al,ar),(sl,sr)=box
    assert F(5)<=ql<=qr<=CUT[-1] and 0<=al<=ar<=1 and 0<=sl<=sr<=1
    # S,L and H primitive counts as fractions of d: as,a(1-s),1-a.
    p=(ar*sr,ar*(1-sl),1-al)
    slots,L=build_support(ql,qr)
    tasks=[(ty,h,j,E) for ty,h,j,E in L if all(p[t]>0 for t in ty)]
    edge=sorted({x[:3] for t,h,j,E in tasks for x,k in E})
    A=defaultdict(dict)
    for i,(a,b,h) in enumerate(edge):
        A['edge',a,b][i]=F(1)
        for t in range(3):
            if p[t]:A['completion',a,b,h,t][i]=-p[t]
    for i,(ty,hs,j,E) in enumerate(tasks,len(edge)):
        A['clock',j][i]=F(1)
        A['type',*ty][i]=F(1)
        A['lower',][i]=F(-1)
        if max(ty)<2:A['lll',][i]=F(1)
        if ty.count(2)==1 and hs==(1,1,2):A['bad',][i]=F(1)
        for x,k in E:A['completion',*x][i]=F(k)
    # A dummy can only add expensive mass. The actual cubic packing
    # has zero here; this makes proposal LP always feasible for dual extraction.
    A['lower',][len(edge)+len(tasks)]=F(-1)
    B={}
    for k in sorted(A):
        t=k[0]
        if t=='edge':
            a,b=k[1:]
            B[k]=CAP*p[a]*p[b]/(1+(a==b))
        elif t=='completion':B[k]=F(0)
        elif t=='clock':
            l,r=slots[k[1]];B[k]=r-l+TIME
        elif t=='type':
            ty=k[1:];B[k]=CAP*prod(p[i] for i in ty)/prod(factorial(c) for c in Counter(ty).values())
        elif t=='lower':B[k]=ETA-1
        elif t=='lll':B[k]=6-ql
        elif t=='bad':B[k]=(6-ql)/2
        else:raise ValueError(k)
    C=[F(h) for a,b,h in edge]+[F(0)]*len(tasks)+[F(100)]
    return A,B,C
def coefficients(A,C,y):
    out=[F(0)]*len(C)
    for k,w in y.items():
        for i,a in A[k].items():out[i]+=w*a
    return out
def verify(box,y):
    A,B,C=model(box)
    assert set(y)<=set(B) and all(v<=0 for v in y.values())
    out=coefficients(A,C,y)
    assert all(a<=b for a,b in zip(out,C))
    return sum(B[k]*v for k,v in y.items())-box[0][1]
def split(box,k):
    l,r=box[k];m=(l+r)/2
    return tuple(box[:k]+((a,b),)+box[k+1:] for a,b in ((l,m),(m,r)))
