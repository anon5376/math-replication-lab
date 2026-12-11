import sys,hashlib
from pathlib import Path
b=Path(sys.argv.pop(1)).read_bytes()
assert hashlib.sha256(b).hexdigest()=="0f0bab995b3038cde4026d7b2ca68c61955d097ffabfbb0c85126132dccac23a"
core=b.decode().split("\nRANGES=",1)[0]
core=core.replace("eta=F('.000181')","eta=F('.000170')").replace('F(".000222")','F(".000207")')
a=' if j==1:return (F(0),F(-1,2),F(1),F(1,2))'
assert a in core
core=core.replace(a,''' if j==1:return (F(".785"),F("-.075"),F(".9"),F(".075"))
 if j==2:return (CX,-SY,F(".600"),SY)
 if j==3:return (F(".260"),F(".260"),F(".765"),F(".765")) if phase==1 else (F("-.765"),F(".260"),F("-.260"),F(".765"))''')
a='  dx=(xh-xl)/2;dy=(yh-yl)/2;z=((xh+xl)/2,(yh+yl)/2)'
assert a in core
core=core.replace(a,'''  if j==2 and (xh*xh+max(yl*yl,yh*yh)<F(".555")**2 or (F(0) if yl<=0<=yh else min(abs(yl),abs(yh)))>SLOPE*xh):continue
  if j==3 and (min(abs(xl),abs(xh))*F(".62")>yh or yl*F(".62")>max(abs(xl),abs(xh))):continue
'''+a)
s=sys.argv[1:]
case=s[0];T="1.0512" if case=="early" else "1.0508"
sys.argv=[sys.argv[0],T,"verify"]
n={};exec(compile(core,"actual all-four-root near-axis analysis","exec"),n,n)
F=n["F"]
if case=="early":
 n.update(CX=F(".546"),SY=F(".108"),SLOPE=F(".183"))
 rs=[(83500,83527),(83527,83600),(83600,83700),(83700,83900),(83900,84000)]
elif case=="zero":
 n.update(CX=F(".539"),SY=F(".144"),SLOPE=F(".248"))
 rs=[(83400,83425),(83425,83450),(83450,83500),(83500,83527),(83527,83600),(83600,83700)]

# Exact common-grid and component bounds for both real root orientations.
eta=n["eta"];pl,pu=n["pl"],n["pu"];mesh=F(1,10**10);err=F(".000207")
assert F(400)*pu/((5*10**7)**4*(1-eta))<mesh
assert err>eta/(1-eta)*(1+2/(3*pl))+mesh
assert (err-mesh)**2>((eta/(1-eta))**2)*(1+(2/pl)**2)
R,H,C0=F(".834"),F(".840"),F("1.0512")
B,C=1-R*C0,H*(C0-1)
m=F(".765");p2=F(".6");d=F(".62")
assert p2**4>B*p2+C+H*(eta/(1-eta)+mesh) and 4*p2**3>B
qmin,qmax=2*R/(3*pu),2*H/(3*pl)
assert m**4>B*m+C+qmax+err and 4*m**3>B
radius=B*m+C+err
assert qmin-radius>8*F(".260")**4
assert radius<qmin*4*d*(1-d*d)/(1+d*d)**2
assert F(".788032")*(1-F(".074416")**2/2)>F(".785")
assert F(".9")*F(".074416")<F(".075")
assert (1+F(".615"))/2<F(".9")**2
assert F(".615")**4>B*F(".615")+C+H*(eta/(1-eta)+mesh)
theta=F(".18" if case=="early" else ".24")
assert F(".555")*(1-theta**2/2)>n["CX"]
assert F(".600")*theta<=n["SY"]
assert theta/(1-theta**2/2)<n["SLOPE"]
assert rs[0][0]==(83500 if case=="early" else 83400)
assert rs[-1][1]==(84000 if case=="early" else 83700)
assert all(a[1]==b[0] for a,b in zip(rs,rs[1:]))
worst=F(1);count=0
for phase in [1,3]:
  cs=[[(F(re,100000),F(im,100000)) for re,im in rr] for rr in n["CO"][phase]]
  mins=[n["mins"](u) for u in cs]
  term=cs[3][0][0]-cs[3][2][0]/3
  m0=2*term/(pu if term>=0 else pl);hi=n["maxsemicirc"](cs[3]);assert hi>=m0
  force=(m0-eta*hi-sum(map(n["norm1"],cs[3]))*mesh)/(1-eta)
  for ix,(a,b) in enumerate(rs):
   if len(s)>1 and ix not in map(int,s[1].split(",")):continue
   l,h=F(a,100000),F(b,100000);q=F(T)
   caps=[F(k,100000) for k in ((-91290,24700,-10630,5100) if phase==1 else (-92652,12035,-18673,10706))]
   budget=min(mins[0]+q*x*mins[1]+(1-q*x)*mins[2]+(q-1)*x*mins[3]+x*force for x in (l,h))
   assert budget>sum(caps),(case,phase,l,h,budget-sum(caps))
   bump=(budget-sum(caps))/8;caps=[x+bump for x in caps]
   for j,W in enumerate(caps,1):
    facts=n["sup_proof"](*n["dat"](l,h,j),*(row[j-1] for row in cs),j,phase,W)
    print("verified signed near-axis cap",case,phase,j,l,h,*facts,flush=True)
    count+=1
   worst=min(worst,budget-sum(caps))
assert count
print("complete near-axis bands",case,count,"strict",float(worst),flush=True)
