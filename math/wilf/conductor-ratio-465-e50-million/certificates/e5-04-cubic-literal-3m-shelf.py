"""E1 true two-color check with an untrimmed upper threshold and shared exception accounting."""
from fractions import Fraction as F
from collections import Counter
A=F("3.11233")-3; R=F(".9125"); C=3/R; E=50000000
stat=Counter(); deepest=0
# Forms (x,y,z) mean x*b+y*v+z>=0. Inputs s=2b-A>0 and x∈[x0,x1], y∈[y0,y1].
def build(x0,x1,y0,y1):
    # x high, y upper. Bounding all polynomial factors individually upward is conservative.
    CH=C*x1*(1-x0)**2; CU=C*y1*y1*(1-y0); CJ=2*C*x1*(y1-x0)*(1-y0)
    h,u,j=x1,y1,x1+y1
    forms=[(1,-1,-A),(2,0,-A),(0,1,0),(2,-3,0),
           # s>=max(2b-v,3v,1.5b)
           (0, 1,-A),(2,-3,-A),(F(1,2),0,-A),
           # s h>=b and >=2b-2v; adding CH, >=3b-2v and >=4b-4v
           (2*h-1,0,-A*h),(2*h-2,2,-A*h),
           (2*h-3,2,CH-A*h),(2*h-4,4,CH-A*h),
           # s u>=b+v; with CU >= b+2v
           (2*u-1,-1,-A*u),(2*u-1,-2,CU-A*u),
           # s(h+u)+CJ>=max(2b+2v,3b)
           (2*j-2,-2,CJ-A*j),(2*j-3,0,CJ-A*j)]
    lam,gam,chi,pre,he,bb0,bb1=budget
    dG=pre; cp=gam*h
    dH=dG+chi; dU=dG+cp; delta=2*lam/3
    u0=delta+dH+dU+he
    u1=dG+2*dU+he
    u2=(3*u0+u1)/4
    # At a genuine earlier pair the extending axis is already high and hence upper.
    # The early-pair and truly no-high events cannot coincide on an accepted word.
    # Uncolored row 3v already forces 2b−3v>delta; v is the exact upper cutoff.
    joint=4*dG+2*chi+2*cp+he*j
    err=[dG+dU+he,0,0,0,u0,u1,u2,
         dH+he*h,delta+dH+he*h,
         delta+2*dH+he*h,2*delta+2*dH+he*h,
         2*dG+cp+he*u,3*dG+2*cp+he*u,
         joint,delta+joint]
    assert len(err)==len(forms)
    forms=[(u,v,w+z) for (u,v,w),z in zip(forms,err)]
    return forms

def feasible(x0,x1,y0,y1):
    forms=build(x0,x1,y0,y1)
    pos=[v for v in forms if v[1]>0];neg=[v for v in forms if v[1]<0]
    brules=[(v[0],v[2]) for v in forms if v[1]==0]
    for a,k,c in pos:
        for b,l,d in neg: brules.append((a*(-l)+b*k,c*(-l)+d*k))
    lo,hi=budget[-2:]
    for k,l in brules:
        if k==0:
            if l<0:return False
        elif k>0: lo=max(lo,F(-l,k))
        else: hi=min(hi,F(-l,k))
        if lo>hi:return False
    return True

def check(x0,x1,y0,y1,n):
    global deepest
    stat['visited']+=1;deepest=max(deepest,n)
    if x0>y1:stat['empty ordering']+=1;return
    x1=min(x1,y1);y0=max(y0,x0)
    if not feasible(x0,x1,y0,y1):stat['infeasible LP']+=1;return
    if n>=65: raise RuntimeError(('unresolved',x0,x1,y0,y1,n))

    if x1-x0>=y1-y0:
        h=(x1+x0)/2;check(x0,h,y0,y1,n+1);check(h,x1,y0,y1,n+1)
    else:
        h=(y1+y0)/2;check(x0,x1,y0,h,n+1);check(x0,x1,h,y1,n+1)


# For Q<=4 the rank-two part of the real seed gives the literal [3m,c) cap
# for all-cheap residue additions. Use each Q band's own fixed L.
Ce=F(".002714418");pre=F(".0005663");he=F(177,E); ep=F(".0001")
G=F(7547,7500);k=A+3
assert E*Ce**3>1 and (3*G)**3>R*k**3
assert 5*Ce**2/(F(".5")*(1-pre))<ep
maxs=[]
for j in range(321,400):
    a,b=F(j,100),F(j+1,100)
    b0,b1=(a-3)/2,(b-3)/2
    nu=(1-pre)*k+b0-pre
    if nu>=b:continue
    assert a>3 and b<=4 and k*(1-pre)>F("3.11")
    assert b0-pre>he
    lam0=F(".5") if b<=F("3.55") else (F(".65") if b<=F("3.7") else (F(".8") if b<=F("3.85") else F("1.05")))
    ga=lam0*b*Ce
    l=pre+ga+F(1,10**10)
    assert 2*(b+l)/3<3 # Actual seed is below 3m, so its nontrivial rank is two.
    # Actual below-3 parent incidence: three until 4-Q, then one until 4.5-Q.
    shelf=b-(3*(4-b)+min(b-3,F(1,2)))+4*pre
    assert shelf>0
    chi=min(b*Ce/lam0**2,shelf**3*Ce/((1-ep)*lam0*nu)**2)
    # Local true h<=2b-A+he and first genuine high tally with this same chi.
    assert 2*(pre+chi)<A-he
    p0=(b1-pre-chi)/(2*b1-A+he)
    if p0>=1:continue
    assert F(".535")<p0,(a,b,p0)
    dH=pre+chi; dU=pre+ga; delta=2*l/3
    u0=delta+dH+dU+he;u1=pre+2*dU+he
    assert A>u1+delta
    unc=(3*u0+u1)/4
    assert (3*G*(1-pre)/(F("3.25")+unc))**2>F(".84")
    assert F(".84")>3*(1-p0)**2
    budget=(l,ga,chi,pre,he,b0,b1)
    n0=stat["visited"]
    check(p0,F(1),p0,F(1),0)
    maxs.append((stat["visited"]-n0,a,b,ga,chi))
assert maxs
print('actual [3m,c) E5 linked colors',len(maxs),dict(stat),'deepest',deepest,'hardest row',list(map(float,max(maxs))),flush=True)
