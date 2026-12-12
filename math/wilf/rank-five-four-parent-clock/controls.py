if not __debug__:
    raise RuntimeError("Run without the -O option.")

from fractions import Fraction as F
from itertools import combinations_with_replacement as cwr
def control(c,g,weight,heights,m=10000):
    H=c+m-1
    w=sum(g); D=H-w
    K=[(x+D)//m for x in g]
    assert w==weight and c<=w<=H and K==heights
    assert len(set(g))==5 and min(g)>m
    sp={}
    for k in range(H//min(g)+1):
        for z in cwr(g,k):
            x=sum(z)
            if x<=H: sp.setdefault(x%m,[]).append((x,z))
    assert all(x>c-1 for x,z in sp.get((c-1)%m,[]))
    assert sp[w%m]==[(w,tuple(g))]
    assert all([z for v,z in sp[x%m] if v<=x]==[(x,)] for x in g)
    # An independently filled Apéry table: smallest representative obtained from original axes or the conductor interval.
    ap=[min([c+(j-c)%m]+[x for x,z in sp.get(j,[])]) for j in range(m)]
    assert max(ap)==H and ap[w%m]==w
    assert all(ap[(w-x)%m]==w-x for x in g)
    # Every primitive among the filled sites necessarily lies in the conductor interval.
    # Non-filled primitives are precisely the 5 given axes, since all others are composite.
    raw=list(g)+[x for x in ap if x>=c and not any(v==x for v,z in sp.get(x%m,[]))]
    # Verify the actual active 4-axis parents at this site, including accepted replacement counts.
    U=F(D,m);q=F(c,m); clocks=[]
    for i,(x,j) in enumerate(zip(g,K)):
        V=F(5*x+1,5*m)+U
        parent=w-x
        assert j==(H-parent)//m==int(V)
        t=1-(V-j)
        assert t==(F(5*parent+4,5*m)-q)%1
        clocks.append(t)
        live=set()
        for y in raw:
            if y in g and y!=x: continue
            u=parent+y
            if u>H or u<c: continue
            if ap[u%m]==u: live.add(y)
        assert live=={x}
    assert sum(K)==q-4+4*U+sum(clocks)
    n=sum((H-x)//m for x in ap)
    wilf=(len(raw)+1)*n-c
    assert wilf>=0
    print('control',c,m,w,U,K,'e,n,Wilf',len(raw)+1,n,wilf,'mean clock',sum(clocks)/5)
control(383000,[84911,75701,76101,76301,76462],389476,[8,7,7,7,7])
control(383000,[67132,67134,85012,85201,85653],390132,[6,7,8,8,8])
control(382500,[76126,77916,78224,78110,78248],388624,[8,8,8,8,8])
control(765000,[171126,150200,150400,151820,152578],776124,[9,7,7,8,8],20000)
control(379750,[65331,79961,79968,79981,79997],385238,[6,8,8,8,8])
control(380000,[65331,79961,79968,79981,79997],385238,[7,8,8,8,8])
control(320000,[65001,64311,64534,65700,65453],324999,[7,6,6,7,7])
control(382500,[85230,75710,75910,75815,75959],388624,[8,7,7,7,7])
control(765000,[173700,150500,150540,150800,150584],776124,[9,7,7,7,7],20000)
control(401600,[80121,81234,82456,83012,83297],410120,[8,8,8,8,8])
