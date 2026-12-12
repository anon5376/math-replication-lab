
from fractions import Fraction as F
from functools import lru_cache
E=5*10**7; Q=F("4.720"); G=F("1.0041335")
B=F(".011892072"); C=F(".002714418"); J=F(".109050774"); eta=F(".001602")
m0=F(E**3,15); m4=F(E**4,100); Pi=F(355,113); Pl=F(333,106)
assert E*B**4>=1 and E*C**3>1 and E*J**8>=1
other=6*Q/E+B*B
assert 5*(1-other)>Q and (Q/5)**5*120<4**4
p=F(".43635"); assert other+4*J<p
def a5(p):return ((Q-4*(1-p))/5)**5*120/(24*(1-p))
def ceil4(v,N=10**8):
    l,h=0,N
    assert 0<=v<1
    while h-l>1:
        m=(l+h)//2
        if F(m,N)**4>v:h=m
        else:l=m
    return F(h,N)
for _ in range(4):
    k=ceil4(a5(p))
    p=other+k*B
    assert 0<p<1
    print("raw rank contraction",float(k),float(p))
assert ((4*(1-p)/Q)*(1-F(1,E)))**4/24>F(".01")
alpha=(6*Q+100)/E
assert alpha+B*ceil4(a5(p))<eta

rem=eta/(1-eta); mesh=4*Pi/m4/(1-eta)
rel=F(".001947"); rel2=rem+mesh
assert (rel-mesh)**2>rem**2*(1+(2/Pl)**2)
assert rel>rem*(1+2/(3*Pl))+mesh
assert F(".875")*rel<F(".001704")
r=F(".95")
assert F(".478")**4>1-r+rel
assert r*F(7,11)-(1-r+rel)>((1+F(".478"))/2)**2
assert (4*(1-eta))**4>r*F("4.045")**4

lam=F(".69"); eSmall=F(".000032")
assert (1+F(1,E))/2*B**3<eSmall*lam*4*(1-eta)/100
assert lam*B<F(".011")
assert Q/(1-eta)<5
qmesh=F(2,m4); amesh=F(10,m4)
@lru_cache(None)
def cbrt(x,G=10**9):
    a,b=0,256*G
    assert 0<x<F(256)**3
    while b-a>1:
        n=(a+b)//2
        if F(n,G)**3>=x:b=n
        else:a=n
    return F(b,G)
def scalar(nu,Tw,lossmax,Tmax,Tpaired,strict=False):
    prove=[]
    for i in range(4715,4720):
        q,qh=F(i,1000),F(i+1,1000);D=qh-4;z=(q-4)/3
        s0=5*D-min(D,F(1,3))+4*alpha+eta+amesh
        g=lam*qh*B
        br=5-qh+z;br2=F(16,3)-qh+4*z/3
        assert br<br2<=1
        sub=min(s0,qh-3*br-br2+4*eta+amesh)
        da=z-eta-g-qmesh
        assert da>0 and sub>0
        chi=min(qh*B/lam**3,s0**4*B/(lam*(1-eSmall)*nu)**3,s0**2*sub**2*B/(lam*(1-eSmall)*nu)**3)
        rankless=chi+g+min(g,C*cbrt(s0**4/da))+3*alpha+amesh
        weak=rankless+eta
        matched=rankless+(4*Tw-4)*eta
        if strict:
            assert (qh+8)/3+weak < 4*(1-alpha)*Tmax
            assert (qh+8)/3+matched < 4*(1-alpha)*Tpaired
            assert weak<lossmax
        prove.append((weak,(qh+8)/3+matched,q,qh,2*(q-4)/3-weak))
    print("whole raw scalar at independent v",nu,"eta",eta,"maximum loss",float(max(x[0] for x in prove)),"q last",prove[-1][2:4],"matched ceiling",float(max(x[1] for x in prove)/(4*(1-alpha))),"plain ceiling",float(max((x[3]+8)/3+x[0] for x in prove)/(4*(1-alpha))),flush=True)
    return prove


def recharge(tB,rows,RH,Beta):
    rem5=max(qh-4*tB*(1-eta)-s for _,_,_,qh,s in rows)
    print("disjoint fifth loss and ceiling",float(rem5),float(ceil4(rem5**5*RH/(625*E*(1-eta)))))
    assert 0<rem5 and rem5**5<625*E*(1-eta)/RH*Beta**4
def reload(v):
    global eta,qmesh,amesh,rem,mesh,rel2
    eta=v
    rem=eta/(1-eta);mesh=4*Pi/m4/(1-eta); rel2=rem+mesh
raw=scalar(F("4.045"),F("1.08302"),F(".09206"),F("1.08302"),F("1.082750"),True)
exec(compile("from fractions import Fraction as F\nUQ=F('4.720'); R=F('.885'); c=F('1.082750')\nerr=F('.001947')\nas0=R*(c-1)+err; bs0=1-c*R\npl,pu=F(333,106),F(355,113)\n\ndef threshold(j):\n a=2*R/(j*pl) if j else 0\n lo,hi=0,10**6\n while hi-lo>1:\n  m=(lo+hi)//2;v=F(m,10**6)\n  if v**4>as0+bs0*v+a:hi=m\n  else:lo=m\n return F(hi,10**6)\nD=threshold(0);Vs={j:threshold(j) for j in [1,3]}\n\nassert 0<bs0\nassert D**4>as0+bs0*D and 4*D**3>bs0 and c*D>c-1\ndat={}\nfor j in [1,3]:\n V=Vs[j]; u0=2/(j*pl); u1=2/(j*pu)\n assert V**4>as0+bs0*V+R*u0 and 4*V**3>bs0 and c*V>c-1+u0\n assert R*(u1+1)-1-err>((c-1+u0)/c)**4\n A=R*u0; E=as0+bs0*V+R*(u0-u1)\n assert A-E>F(1,20) and A+E<1\n dat[j]=(A,E)\ndef add(z,w):return (z[0]+w[0],z[1]+w[1])\ndef scale(z,v):return (z[0]*v,z[1]*v)\ndef mul(z,w):return (z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0])\ndef re(z,w):return z[0]*w[0]-z[1]*w[1]\ndef n1(z):return abs(z[0])+abs(z[1])\ndef pwr(z,n):\n acc=(1,0)\n for _ in range(n):acc=mul(acc,z)\n return acc\njone=(F(0),F(1)); H=128\ngrid=[]\nfor h in range(H):\n t=F(h,H); w=((1-t*t)/(1+t*t),2*t/(1+t*t))\n for _ in range(4):grid.append(w);w=mul(jone,w)\npowers=[[pwr(w,j) for j in range(1,5)] for w in grid]\ndef mintrig(u):\n cur=sum(j*j*n1(x) for j,x in enumerate(u,1))\n return min(sum(re(x,y) for x,y in zip(u,pow)) for pow in powers)-cur/(2*H*H)\ndef cs(t):return [(F(x,100000),F(y,100000)) for x,y in t]\n# Rounded dual witnesses; their validity is independent of how they were found.\npoly={\n 1:(cs([(-100000,-4118),(47482,-10811),(-19525,17959),(5815,-7239)]),\n    cs([(38446,10248),(-12388,15465),(-23501,11377),(-8342,3210)])),\n 3:(cs([(-100000,-17298),(0,0),(32395,18766),(-13681,-10587)]),\n    cs([(39524,3944),(0,0),(-16146,-3269),(-7477,-3708)]))}\nhilo,hihi=F(70710678,10**8),F(70710679,10**8)\nassert hilo**2<F(1,2)<hihi**2\ndef upper(j,u,v,branch):\n if j%2==0:\n  cur=D*n1(u)+16*D**4*n1(v)\n  sup=max(D*re(u,w)+D**4*re(v,p[3]) for w,p in zip(grid,powers))\n else:\n  A,E=dat[j]; gap=A-E; S=10**10\n  cur=n1(u)*(E/(4*gap)+3*E**2/(16*gap**2))+n1(v)*E\n  vals=[]\n  for w in grid:\n   y=add((A,0),scale(w,E))\n   # The floating fourth root proposes rational co-ordinates only.\n   # The error with respect to the proper branch is then proved arithmetically.\n   app=(float(y[0])+1j*float(y[1]))**.25\n   z=(F(round(app.real*S),S),F(round(app.imag*S),S))\n   assert z[0]>F(3,10) and pwr(z,2)[0]>F(1,20)\n   assert n1(add(pwr(z,4),scale(y,-1)))<F(1,10**8)\n   if j==1:a=re(u,z); b=re(v,y)\n   else:\n    uw=mul(u, (1 if branch==1 else -1,1)); s=re(uw,z)\n    a=s*(hihi if s>=0 else hilo); b=-re(v,y)\n   vals.append(a+b)\n  sup=max(vals)+n1(u)/10**7\n return sup+cur/(2*H*H)\nfor branch,(u,v) in poly.items():\n f,g=mintrig(u),mintrig(v)\n d=[upper(j,x,y,branch) for j,(x,y) in enumerate(zip(u,v),1)]\n h=v[0][0]-v[2][0]/3\n correction=2*R*h/(pu if h>=0 else pl)\n gap=f+(1-R)*g+correction-R*err*sum(map(n1,v))-sum(d)\n print('phase',branch,'lower separation',float(gap))\n assert h>0 and g<=0 and gap>F(1,20000)\n","initial wide 885 ray","exec"),{})
Rfirst=F(".885")
assert (4*(1-eta))**4>Rfirst*F("4.06")**4
assert Rfirst*F("1.0310")**4<1
recharge(F("1.0310"),raw,Rfirst,F(".0003394"))
assert alpha+F(".0003394")<F(".000342")
reload(F(".000342"))
once=scalar(F("4.06"),F("1.08258"),F(".09027"),F("1.08258"),F("1.082520"),True)
odd=F(".000417")
assert (odd-mesh)**2>rem**2*(1+(2/Pl)**2)
assert odd>rem*(1+2/(3*Pl))+mesh
exec(compile("from fractions import Fraction as F\nUQ=F('4.720'); R=F('.884'); c=F('1.082520')\nerr=F('.000417')\nas0=R*(c-1)+err; bs0=1-c*R\npl,pu=F(333,106),F(355,113)\n\ndef threshold(j):\n a=2*R/(j*pl) if j else 0\n lo,hi=0,10**6\n while hi-lo>1:\n  m=(lo+hi)//2;v=F(m,10**6)\n  if v**4>as0+bs0*v+a:hi=m\n  else:lo=m\n return F(hi,10**6)\nD=threshold(0);Vs={j:threshold(j) for j in [1,3]}\n\nassert 0<bs0\nassert D**4>as0+bs0*D and 4*D**3>bs0 and c*D>c-1\ndat={}\nfor j in [1,3]:\n V=Vs[j]; u0=2/(j*pl); u1=2/(j*pu)\n assert V**4>as0+bs0*V+R*u0 and 4*V**3>bs0 and c*V>c-1+u0\n assert R*(u1+1)-1-err>((c-1+u0)/c)**4\n A=R*u0; E=as0+bs0*V+R*(u0-u1)\n assert A-E>F(1,20) and A+E<1\n dat[j]=(A,E)\ndef add(z,w):return (z[0]+w[0],z[1]+w[1])\ndef scale(z,v):return (z[0]*v,z[1]*v)\ndef mul(z,w):return (z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0])\ndef re(z,w):return z[0]*w[0]-z[1]*w[1]\ndef n1(z):return abs(z[0])+abs(z[1])\ndef pwr(z,n):\n acc=(1,0)\n for _ in range(n):acc=mul(acc,z)\n return acc\njone=(F(0),F(1)); H=128\ngrid=[]\nfor h in range(H):\n t=F(h,H); w=((1-t*t)/(1+t*t),2*t/(1+t*t))\n for _ in range(4):grid.append(w);w=mul(jone,w)\npowers=[[pwr(w,j) for j in range(1,5)] for w in grid]\ndef mintrig(u):\n cur=sum(j*j*n1(x) for j,x in enumerate(u,1))\n return min(sum(re(x,y) for x,y in zip(u,pow)) for pow in powers)-cur/(2*H*H)\ndef cs(t):return [(F(x,100000),F(y,100000)) for x,y in t]\n# Rounded dual witnesses; their validity is independent of how they were found.\npoly={\n 1:(cs([(-100000,-4118),(47482,-10811),(-19525,17959),(5815,-7239)]),\n    cs([(38446,10248),(-12388,15465),(-23501,11377),(-8342,3210)])),\n 3:(cs([(-100000,-17298),(0,0),(32395,18766),(-13681,-10587)]),\n    cs([(39524,3944),(0,0),(-16146,-3269),(-7477,-3708)]))}\nhilo,hihi=F(70710678,10**8),F(70710679,10**8)\nassert hilo**2<F(1,2)<hihi**2\ndef upper(j,u,v,branch):\n if j%2==0:\n  cur=D*n1(u)+16*D**4*n1(v)\n  sup=max(D*re(u,w)+D**4*re(v,p[3]) for w,p in zip(grid,powers))\n else:\n  A,E=dat[j]; gap=A-E; S=10**10\n  cur=n1(u)*(E/(4*gap)+3*E**2/(16*gap**2))+n1(v)*E\n  vals=[]\n  for w in grid:\n   y=add((A,0),scale(w,E))\n   # The floating fourth root proposes rational co-ordinates only.\n   # The error with respect to the proper branch is then proved arithmetically.\n   app=(float(y[0])+1j*float(y[1]))**.25\n   z=(F(round(app.real*S),S),F(round(app.imag*S),S))\n   assert z[0]>F(3,10) and pwr(z,2)[0]>F(1,20)\n   assert n1(add(pwr(z,4),scale(y,-1)))<F(1,10**8)\n   if j==1:a=re(u,z); b=re(v,y)\n   else:\n    uw=mul(u, (1 if branch==1 else -1,1)); s=re(uw,z)\n    a=s*(hihi if s>=0 else hilo); b=-re(v,y)\n   vals.append(a+b)\n  sup=max(vals)+n1(u)/10**7\n return sup+cur/(2*H*H)\nfor branch,(u,v) in poly.items():\n f,g=mintrig(u),mintrig(v)\n d=[upper(j,x,y,branch) for j,(x,y) in enumerate(zip(u,v),1)]\n h=v[0][0]-v[2][0]/3\n correction=2*R*h/(pu if h>=0 else pl)\n gap=f+(1-R)*g+correction-R*err*sum(map(n1,v))-sum(d)\n print('phase',branch,'lower separation',float(gap))\n assert h>0 and g<=0 and gap>F(1,20000)\n","reloaded wide 884 ray","exec"),{})
RH=F(".884")
# At this already verified first reload the inherited same-family .0165
# and t>1.05005 harmonic certificates apply, not before.
assert 4*(1-eta)*F("1.05005")>F("4.14")
recharge(F("1.05005"),once,RH,F(".000184"))
assert alpha+F(".000184")<F(".000187")
reload(F(".000187"))
# The inherited t>1.05035 terminal certificate applies at eta<=.000283.
twice=scalar(F("4.14"),F("1.08220"),F(".08848"),F("1.08220"),F("1.082085"),True)
recharge(F("1.05035"),twice,RH,F(".0001776"))
assert alpha+F(".0001776")<F(".000181")
reload(F(".000181"))
final=scalar(F("4.14"),F("1.08220"),F(".08845"),F("1.08220"),F("1.082083"),True)
assert 625*E*(1-eta)/RH>100**5*F(".0001776")
rw=F(".9697")
assert rw**4>RH and (G/F("1.082083"))**4>F(".740")
independent=4*G*(1-alpha)/rw+min(q[4] for q in final)
assert independent>F("4.528")
print("final scope: eta .000181, t<1.082083, rho>.740, independent nu>",float(independent))
