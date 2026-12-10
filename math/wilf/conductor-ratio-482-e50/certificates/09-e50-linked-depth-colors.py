"""Finite robust two-dimensional check: widen every original inequality by 108/100000.
Color boxes only; eliminate the physical parameters b,v by Fourier-Motzkin before bisection.
No scalar v-interval from the first checker is assumed or imported; input is the original (2)-(5).
"""
from fractions import Fraction as F
from collections import Counter
A=F(11065,100000); R=F(457,500); C=3/R
stat=Counter(); deepest=0
# Forms (x,y,z) mean x*b+y*v+z>=0. Inputs s=2b-A>0 and x∈[x0,x1], y∈[y0,y1].
def feasible(x0,x1,y0,y1):
    # x high, y upper. Bounding all polynomial factors individually upward is conservative.
    CH=C*x1*(1-x0)**2; CU=C*y1*y1*(1-y0); CJ=2*C*x1*(y1-x0)*(1-y0)
    h,u,j=x1,y1,x1+y1
    forms=[(2,0,-A),(0,1,0),(2,-3,0),
           # s>=max(2b-v,3v,1.5b)
           (0, 1,-A),(2,-3,-A),(F(1,2),0,-A),
           # s h>=b and >=2b-2v; adding CH, >=3b-2v and >=4b-4v
           (2*h-1,0,-A*h),(2*h-2,2,-A*h),
           (2*h-3,2,CH-A*h),(2*h-4,4,CH-A*h),
           # s u>=b+v; with CU >= b+2v
           (2*u-1,-1,-A*u),(2*u-1,-2,CU-A*u),
           # s(h+u)+CJ>=max(2b+2v,3b)
           (2*j-2,-2,CJ-A*j),(2*j-3,0,CJ-A*j)]
    lam=F('.001145'); he=F(354,10**11)
    # eta_pre plus the tiny common grid guard; gamma, chi independently <.0001856641.
    pre=F('.000058801'); gam=F('.001085769'); chi=gam
    dH=pre+chi; dU=pre+gam*h; dJ=pre+chi+gam*h
    unc=lam+dH+2*dU+he
    err=[0,0,0,unc,unc,unc,
         dH+he*h,lam+dH+he*h,
         lam+2*dH+he*h,2*lam+2*dH+he*h,
         lam+2*dU+he*u,2*lam+3*dU+he*u,
         2*lam+dH+2*dU+dJ+he*j,3*lam+dH+2*dU+dJ+he*j]
    assert len(err)==len(forms)
    forms=[(u,v,w+z) for (u,v,w),z in zip(forms,err)]
    pos=[v for v in forms if v[1]>0];neg=[v for v in forms if v[1]<0]
    brules=[(v[0],v[2]) for v in forms if v[1]==0]
    for a,k,c in pos:
        for b,l,d in neg: brules.append((a*(-l)+b*k,c*(-l)+d*k))
    lo,hi=F(0),F(1,2)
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
    if n>=65: raise RuntimeError(('unresolved',x0,x1,y0,y1))
    if x1-x0>=y1-y0:
        h=(x1+x0)/2;check(x0,h,y0,y1,n+1);check(h,x1,y0,y1,n+1)
    else:
        h=(y1+y0)/2;check(x0,x1,y0,h,n+1);check(x0,x1,h,y1,n+1)
check(F(5608,10000),F(1),F(5608,10000),F(1),0)
print(dict(stat),'max depth',deepest,'unresolved',0)

