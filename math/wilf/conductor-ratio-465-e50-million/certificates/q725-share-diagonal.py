import sys,zlib,base64,hashlib
from fractions import Fraction as F
r=zlib.decompress(base64.b64decode(sys.argv[1])); assert hashlib.sha256(r).hexdigest()=="1c504b960f4da3f98a68cd07e1e3ee68c6d2e227f5a421d16c4a8ccb81ed277a"
p=r.decode().split("bands=[",1)[0]
k='def check(r,h,T,A,H,x0,l0,l1,Pmin=F(0),Zmin=F(".330"),sgn=1):'
assert p.count(k)==1
p=p.replace(k,k.replace('sgn=1):','sgn=1,line=None):'))
k='        m0=Pmin*(c_lo-trig(yt0-K,True,10))*(1-trig(yt0-gam,True,10))'
assert p.count(k)==1
p=p.replace(k,k.replace('Pmin*',''))
k='        for gam,m0,debt in prof:'
assert p.count(k)==1
p=p.replace(k,'''        # On this same actual phase cell the actual completing share is
        # at least Pmin and at least I - beta*psi_hi if P+beta*psi>=I.
        PP=Pmin
        if line is not None:
            assert sgn==1 and line[1]>=0
            PP=max(PP,line[0]-line[1]*k)
        for gam,m0,debt in prof:
            m0*=PP''')
g={};exec(compile(p,"true-completing-mass-phase-frontier","exec"),g,g)
t,C,sl,z,u,v=map(F,sys.argv[2:8])
rr=list(map(F,sys.argv[8].split(",")))
for a,b in zip(rr,rr[1:]):
    A,H=g["principal"](a)
    ok=g["check"](a,b,t,A,H,F(".555"),u,v,F(0),z,1,(C,sl))
    print("typed true shared mass/phase frontier",a,b,t,C,sl,z,u,v,ok,flush=True)
