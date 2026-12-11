from fractions import Fraction as F
from math import factorial
from functools import lru_cache
import sys
piL,piU=F(333,106),F(355,113)
D0,D1=F(".720"),F(".725")
A,Bphi,tilt=map(F,[".788032",".074416",".565"])
eta2=F(".00017004")
@lru_cache(None)
def cos(x,n):
    assert F(0)<=x<=piU
    return sum((-1)**j*x**(2*j)/factorial(2*j) for j in range(n+1))
def phase_loss(l,h):
    assert l<=h and -30<=l<=h<=30
    # Lower angular distance to any multiple of 2*pi, all intervals outward.
    d=min(max(F(0),l-max(2*k*piL,2*k*piU),min(2*k*piL,2*k*piU)-h) for k in range(-6,7))
    d=min(d,piL)
    return 1-cos(d,6)
def ends(v,z):
    L,H=(D0+2*v[0])/3,v[1]+(D1-z)/3
    return L,H
def mul_pos(ir,a,b):
    return min(a*ir[0],a*ir[1],b*ir[0],b*ir[1]), max(a*ir[0],a*ir[1],b*ir[0],b*ir[1])
RE=1-A*cos(tilt+Bphi,9)
def test(r,h,T,x,z,P,anglo,anghi):
    assert F(".834")<=r<=h<=F(".843") and h*T<1
    assert D0+2*z>F(3,4)*(D1+1) and z>=F(".325")
    assert piU*(D1+(D1-z)/3-(D0+F(1,2))/4)+tilt<piL
    assert 1-r*T-4*x**3<0 and T-1-T*x+eta2<0
    budget=(1-r*T)*x+r*(T-1)+r*eta2-x**4
    bmax=1-r*F("1.05035");cmax=h*(T-1)
    def win(v,angle):
        lo,hi=ends(v,z)
        a,b=lo,hi
        aa=(D0/12+2*v[0]/3-F(1,8),D1/12+2*v[1]/3-F(1,8))
        assert aa[0]>0
        sec=1-cos(piL*aa[0]+tilt,10)
        # Whole marked parent impossible by the common tilted first moment.
        if P*sec>RE:return F(10),"first"
        best=F(0);typ=""
        for j in range(24,-1,-1):
            top=lo+(hi-lo)*j/24
            if j==24:
                p=P;typ0="whole"
            else:
                if top<=lo:continue
                # For absolute excess cutoff top, moving D can lower tilt.
                gbeta=1-cos(piL*(top-(D1+F(1,2))/4)+tilt,10)
                if gbeta<=sec:continue
                p=P-max(F(0),RE-P*sec)/(gbeta-sec);typ0="early-mark"
                if p<=0:continue
            pu=min(F(1),RE/sec)
            d=(aa[0],top-(D0+F(1,2))/4)
            assert d[1]>=d[0]
            l3,h3=mul_pos(d,6*piL,6*piU)
            l4,h4=mul_pos(d,8*piL,8*piU)
            deltaB=phase_loss(l3-3*angle[1],h3-3*angle[0])
            deltaC=phase_loss(l4-4*angle[1],h4-4*angle[0])
            db,dc=x*deltaB/pu,deltaC
            q=p**4
            LB=db*q+(dc-db)*max(F(0),q-bmax*pu) if db<=dc else dc*q+(db-dc)*max(F(0),q-cmax)
            if 2*v[0]>1:LB=max(LB,x*p**3*deltaB)
            if LB>best:best,typ=LB,typ0
        return best,typ
    todo=[((z,D1),(anglo,anghi),0)];n=0;ming=F(1);cnt={}
    while todo:
        v,psi,d=todo.pop();n+=1
        low,typ=win(v,psi)
        if low>budget:
            ming=min(ming,low-budget);cnt[typ]=cnt.get(typ,0)+1
        elif d>=20:
            print("checked true rejected high-class gap retained",[(str(a),str(b)) for a,b in (v,psi)],"lower",float(low),"even budget",float(budget),n,cnt,flush=True)
            return False
        else:
            k=0 if 8*(v[1]-v[0])>psi[1]-psi[0] else 1
            a=list((v,psi));m=(a[k][0]+a[k][1])/2
            c=a[:];c[k]=(a[k][0],m);a[k]=(m,a[k][1])
            todo.append((*c,d+1));todo.append((*a,d+1))
    print("true rejected high-class exact scope",r,h,T,x,z,P,anglo,anghi,n,cnt,"min strict",float(ming),flush=True)
    return True
assert test(*map(F,sys.argv[1:]))
