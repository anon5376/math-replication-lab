
from fractions import Fraction as F
N=256
def a(x,y):return x[0]+y[0],x[1]+y[1]
def s(x,t):return x[0]*t,x[1]*t
def m(x,y):return x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0]
def l1(x):return abs(x[0])+abs(x[1])
def powers(x):
    p=(F(1),F(0))
    for i in range(4):
        p=m(p,x);yield p
def ev(p,x):return sum(m(v,h)[0] for v,h in zip(p,powers(x)))
def ar(q,n=24):return sum((-1)**j*F(1,q**(2*j+1)*(2*j+1)) for j in range(n))
pl,ph=F("3.14159265358979323846"),F("3.14159265358979323847")
p=16*ar(5)-4*ar(239);ep=F(16,5**49*49)+F(4,239**49*49)
assert pl<p-ep<p+ep<ph
P=(pl+ph)/2
sa,sb=F("1.73205080756887729352"),F("1.73205080756887729353")
assert sa*sa<3<sb*sb
tau=(F(1,2),(sa+sb)/4)
ring1=[((1-t*t)/(1+t*t),2*t/(1+t*t)) for t in (F(i,N) for i in range(N+1))]
ring2=[(-y,x) for x,y in ring1]
ring3=[(-x,-y) for x,y in ring1]
ring4=[(y,-x) for x,y in ring1]
ring=ring1+ring2+ring3+ring4
half=ring4+ring1
assert all(x>=0 for x,y in half)

def minmax(p,ring):
    cur=sum(j*j*l1(v) for j,v in enumerate(p,1))/(2*N*N)
    vals=[ev(p,x) for x in ring]
    return min(vals)-cur,max(vals)+cur

def cube_upper(B):
    den=10**12;lo,hi=0,den
    assert B>0 and F(hi,den)**3>B
    while hi-lo>1:
        k=(hi+lo)//2
        if F(k,den)**3>=B:hi=k
        else:lo=k
    return F(hi,den)

def root(w):
    # Float proposes the rational; only exact identity bounds certify its accuracy.
    zz=complex(*map(float,w))**(1/3)
    z=tuple(F(round(t*10**12),10**12) for t in (zz.real,zz.imag))
    assert z[0]>0 and 2*abs(z[1])<z[0]
    r=a(m(z,m(z,z)),s(w,-1))
    assert l1(r)<F(1,10**10)
    # Actual principal root q has |arg q|<pi/6, |q|>.44.
    # In z^2+z*q+q^2 all real parts are positive; Re(q^2)>.44^2/2>1/12.
    assert F(".44")**2/2>F(1,12)
    return z

def sup(j,U,V,R,B,branch):
    if j%2==0:
        r=cube_upper(B)
        values=[]
        for z0 in ring:
            z=s(z0,r)
            values.append(a(m(U,z),m(V,m(z,m(z,z))))[0])
        return max(values)+(r*l1(U)+9*r**3*l1(V))/(2*N*N)
    C=2*R/P if j==1 else -2*R/(3*P)
    L=F(".44")
    assert abs(C)-B>L**3 and abs(C)+B<1
    Csign=1 if j==1 else -1
    t=(F(1),F(0)) if j==1 else (tau if branch==1 else (F(-1),F(0)))
    values=[]
    for x in ring:
        w=s(x,B)
        y=root((abs(C)+Csign*w[0],Csign*w[1]))
        values.append(a(m(m(U,t),y),m(V,w))[0])
    # C differs from true center by <10^-20; the term using x^3-C_j pays this.
    # The rotation approximation and root approximation together cost <2*10^-9.
    cur=l1(U)*(B/(3*L**2)+2*B**2/(9*L**5))+B*l1(V)
    return max(values)+cur/(2*N*N)+F(2,10**9)*l1(U)+F(1,10**20)*l1(V)

def verify(R,eps,phase,vec):
    U=[(F(vec[i],10**6),F(vec[i+1],10**6)) for i in range(0,8,2)]
    V=[(F(vec[i],10**6),F(vec[i+1],10**6)) for i in range(8,16,2)]
    assert 2*R*(ph-pl)/(2*pl*P)<F(1,10**20)
    B=1-R+eps+F(1,10**20)
    mU=minmax(U,ring)[0]; mV=minmax(V,ring)[0]; hV=minmax(V,half)[1]
    assert mV<=hV
    gap=mU+(1-R+eps/2)*mV-eps*hV/2-sum(sup(j,u,v,R,B,phase) for j,(u,v) in enumerate(zip(U,V),1))
    # R|U_{m,j}-U_j|<10^-10, where U_m is the actual full grid, not the probe U.
    gap-=F(1,10**10)*sum(map(l1,V))
    print("joint positive cubic",R,eps,phase,float(gap),flush=True)
    assert gap>0

rows=[["0.9125","0.0049",1,[-1000000,267949,592617,-341094,-234218,234432,41517,-73296,486137,-51786,-1502,374545,-329108,45852,47465,-1172]],["0.9125","0.0049",3,[-1000000,0,0,0,376191,0,-178190,0,481052,0,0,0,-392508,0,100808,0]]]
for r,e,b,v in rows:verify(F(r),F(e),b,v)
