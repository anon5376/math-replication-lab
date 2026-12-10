# Five generators: missing-section expansion cuts the multiplicity bound to 2,694,435

**Theorem.** Any five-generator counterexample to Wilf has multiplicity at most \(2{,}694{,}435\). Together with the independent [least-generator bound](linear-conductor.md), the same estimate gives \(c<29{,}893m\). These are finite reductions, not a proof of the remaining cases.

## 1. General missing-section inequality

Let d≥2. Let D be any bounded measurable coordinatewise downset in the positive orthant, lying inside the unit coordinate simplex, and let T be that simplex. Boundary conventions are immaterial. Denote its retained volume by vol(D)/vol(T)=1/theta∈(0,1), and radial terminal distance by r(p)∈[0,1] in direction p∈Δ={p≥0,sum p_i=1}. Directions use normalized uniform (d−1)-volume on Δ. Define

    F(v)=v^(d−1) Pr(r<v),       0≤v≤1.
    lambda=1−1/theta=d integral_0^1 F(v) dv.
    t=d theta E[r^d(1−r)].

**Lemma.** With lambda in (0,1),

    t ≥ (theta−1)(1−lambda^(1/d)).                        (1)

Proof. Let M_v be the missing upward part of the hyperplane with sum coordinates v. Its normalized (d−1)-volume is F(v), where the normalization divides by vol_{d−1}(Δ). Whenever s<v, M_s+(v−s)Δ⊆M_v by coordinatewise upward closure of the complement inside the orthant. Translate the two hyperplanes to their common parallel (d−1)-dimensional linear space and apply the classical Brunn–Minkowski inequality. If F(s)>0 this gives

    F(v)^(1/(d−1)) ≥ F(s)^(1/(d−1)) + v−s.                (2)

Set z=1−lambda^(1/d) and F_*(v)=(v−z)_+^(d−1), the missing-section volume of a single excluded orthant whose anchor has weight z. Then d integral F_*=(1−z)^d=lambda. The onset v_0=inf{v:F(v)>0} satisfies v_0≥z: if v_0<z, letting s decrease toward v_0 in (2) gives F(v)≥(v−v_0)^(d−1) above v_0 and a strictly larger integral than lambda/d. Also above v_0 the function v−F(v)^(1/(d−1)) is nonincreasing. So F−F_* crosses at most once from negative to positive; it is nonpositive below v_0 to start. Equality of their unweighted integrals now gives integral v F≥integral v F_* (subtract a crossing point times the zero difference, or handle the equality-only case). Finally

    E[r^d−r^(d+1)] = (d+1) integral v F(v) dv−d integral F(v) dv.
    (d+1) integral v F_*(v) dv−d integral F_*(v) dv = z lambda/d.

Substitute into t to get (1). The formula is sharp for a single excluded orthant as a continuous shape; no assertion that this extremizer is a genuine Apéry tile. Formula (2) explicitly starts only after a positive missing section. It does not assume any density lower bound on a zero-section Minkowski summand.

## 2. Apply to the actual four-dimensional tile

Let a_1<...<a_4 be the nonmultiplicity generators, A=a_1, C=a_4, S=sum a_i, P=product a_i, and let H be the maximum true canonical weight. Use the actual tile D+[0,1)^4 of the kernel lattice of covolume m, and then scale individual coordinates by a_i/(H+S). The result is a coordinatewise downward closed subset of the unit simplex. Its complement is upward closed up to its positive orthant ambient space, so all hypotheses of §1 hold. With R=H+S and tau=4H−5 mean Apéry weight, direct one-cell and radial integration give

    theta = R^4/(24 P m),      t = (tau+1.5 S)/R.

Each tilepoint lies in the simplex and translates of the tile cover R^4; hence by [Fu–Xue–Zong's proved four-simplex lattice covering bound](https://epubs.siam.org/doi/10.1137/22M1514155), theta≥343/264. The right side of (1) is increasing in theta: write q=(1−1/theta)^(1/4) to express it as q^4/(1+q+q^2+q^3). Using q>6927607/10^7 (check fourth powers at theta=343/264) gives the strict exact bound

    t > 91939/10^6 = .091939.                              (3)

This replaces the earlier .0221 signed-angle bound, without using the minimum physical weight of a missing word, the spacing of prefix winners, or any small-projection count. The head identities and simple/strong aspect estimates below are unchanged; only their minimum valid multiplicity changes.

## 3. Effective consequence

The [signed-winner proof](README.md), §3, gives the elementary comparison (with alpha=207/500)
    S/A ≤ 1+[1.5+2.5 tau/A]/alpha
when H>5 tau, and under negative W, tau<1.5m<A*1.5. Thus U=S/A< U0=2832/207 for all m>330. Combined with P/A^4≥U−3 and (3), the basic aspect estimate alone gives m≤9,882,970. The exact base estimate maximizes [1.5(U+1)]^4/(U−3) at U0, by checking both endpoints of the allowable interval 4≤U≤U0 and the derivative's sole interior minimum.

For the stronger result we use the same factorial-tail recurrence, polynomial envelope, and ten-moment corner optimization from that companion, but justify its H/C>13 and H/m>79 in the range m≥2,000,000. The other proof inputs do not change. Let V=U0−3 and v=C/A∈[1,V]. Setting B=(24 theta0 m)^(1/4) and using P≥CA^3 gives H/C≥B/v^(3/4)−U0/v. To get H/C>13 it suffices B>13 v^(3/4)+U0/v^(1/4). The right side increases for v≥1 since 39v>U0, so check the fourth-power inequality B^4>(13V+U0)^4/V at m=2,000,000. The simple ordinal count m≤(H/A+4)^4/24 gives H/A>79 there, hence H/m>79.

The only weaker constant previously using H/m>100 was the optimized head-ratio denominator. It remains sufficient with 79:
    1.5/[.86−.225/79] < 7/4.
The denominator at h_1=s remains strictly positive. Accordingly the same ten-moment aspect check still proves
    (tau+1.5 S)^4/P <6003.
All Bernstein and univariate envelope checks are replayed below unchanged, and the lower multiplicity thresholds and exact combination are reconstructed independently.

By (3) and theta≥343/264,
    m < 6003/[24 (343/264) (.091939)^4].
The floor of the right-hand side is exactly 2,694,435, exceeding 2,000,000 and so already including every m below the moment range. This proves the theorem.

For the conductor use the separate [physical shell theorem](linear-conductor.md), giving A<420m. When H>7.5m we have H>5tau and hence S/m<(1+1.5/alpha)420+3.75/alpha. Equation (3) gives H/m<1.5/.091939+(1.5/.091939−1)S/m. Since m≥5, c/m=H/m−1+1/m<29892.295612, so c<29,893m. If H≤7.5m this is immediate. This corollary does not use the separate multiplicity cutoff.

## 4. Replay

The first JavaScript block contains the exact rational arithmetic and the interval-subdivided Bernstein proof of the quoted ten-moment bounds, not any floating acceptance test. The second independently constructs the genuinely weighted tiles for seven e=5 semigroups by Dijkstra and direct membership, reconstructs the missing-section polynomial by box inclusion–exclusion, checks exact volume and the first radial moment, and checks 1,462 sampled Brunn–Minkowski increments and the integrated conclusion. For the exact increment test, if a=F_phys(s)>0, b=F_phys(v), h=v−s>0, then b^(1/3)−a^(1/3)≥h is equivalent to b−a−h^3≥0 and (b−a−h^3)^3≥27 h^3 ab. The controls check mechanism, not a substitute for the symbolic proof. Run `node check_missing_sections.js` and `node check_missing_section_controls.js`.

```js
"use strict";
const ck=(ok,s)=>{if(!ok)throw Error(s);};
function gcd(a,b){if(a<0n)a=-a;while(b){const t=a%b;a=b;b=t;}return a;}
function Q(a,b=1n){if(b<0n){a=-a;b=-b;}const g=gcd(a,b);return [a/g,b/g];}
const add=(a,b)=>Q(a[0]*b[1]+a[1]*b[0],a[1]*b[1]);
const neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b));
const mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]),pow=(a,n)=>Q(a[0]**BigInt(n),a[1]**BigInt(n));
const gt=(a,b)=>a[0]*b[1]>b[0]*a[1],ge=(a,b)=>a[0]*b[1]>=b[0]*a[1];
const zero=Q(0n),one=Q(1n),two=Q(2n);
const binom=(n,k)=>{if(k<0||k>n)return 0n;let b=1n;for(let i=1;i<=k;i++)b=b*BigInt(n-i+1)/BigInt(i);return b;};
function mon(i,j,c=one){return c[0]===0n?new Map():new Map([[i+","+j,c]]);}
const C=a=>mon(0,0,a);
function padd(a,b){const p=new Map(a);for(const[k,c]of b){const d=add(p.get(k)||zero,c);if(d[0]===0n)p.delete(k);else p.set(k,d);}return p;}
function pscale(a,b){let p=new Map();for(const[k,c]of a){const d=mul(b,c);if(d[0]!==0n)p.set(k,d);}return p;}
function pmul(a,b){let p=new Map();for(const[k,c]of a){const [i,j]=k.split(",").map(Number);for(const[l,d]of b){const [s,t]=l.split(",").map(Number),id=(i+s)+","+(j+t),v=add(p.get(id)||zero,mul(c,d));if(v[0]===0n)p.delete(id);else p.set(id,v);}}return p;}
function certificate(p,emax,xmax){
 const v=Array.from(p).map(([k,c])=>[...k.split(",").map(Number),c]);
 const n=Math.max(0,...v.map(a=>a[0])),m=Math.max(0,...v.map(a=>a[1]));
 const B=Array.from({length:n+1},(_,i)=>Array.from({length:m+1},(_,j)=>{
  let r=zero;for(const [k,l,c]of v)if(k<=i&&l<=j){const numerator=binom(i,k)*binom(j,l),denominator=binom(n,k)*binom(m,l);
   r=add(r,mul(c,mul(Q(numerator,denominator),mul(pow(emax,k),pow(xmax,l)))));
  }return r;
 }));
 function split(b,axis){
  if(axis===0){
   let L=[],R=[],v=b.map(row=>row.slice());
   while(v.length){L.push(v[0]);R.unshift(v.at(-1));v=v.slice(0,-1).map((row,i)=>row.map((x,j)=>div(add(x,v[i+1][j]),two)));}
   return [L,R];
  }
  const T=z=>z[0].map((_,j)=>z.map(row=>row[j]));
  return split(T(b),0).map(T);
 }
 let stack=[[B,0]],nodes=0,maxD=0;
 while(stack.length){
  const [z,d]=stack.pop();nodes++;maxD=Math.max(maxD,d);
  if(z.every(row=>row.every(c=>c[0]>=0n)))continue;
  ck(d<=24,"unproved Bernstein box");
  const axis=n&&m?d%2:n?0:1;
  for(const w of split(z,axis))stack.push([w,d+1]);
 }
 return [nodes,maxD,n,m];
}
const risk=Q(9n,10n),nDegree=10;
const A=[new Map(),C(one)],B=[new Map(),new Map()],F=[C(one)];
for(let j=0;j<nDegree;j++){
 const x=padd(mon(0,1),mon(1,0,Q(-BigInt(j))));F.push(pmul(F[j],x));
 if(j===0)continue;
 const d=padd(C(one),mon(1,0,Q(-BigInt(j)))),s=Q(BigInt(j+2),BigInt(j+5));
 A[j+1]=pscale(pmul(d,A[j]),s);
 B[j+1]=pscale(padd(pmul(d,B[j]),pscale(F[j],Q(BigInt(j+1)))),s);
}
const st=[[1n]];
for(let i=1;i<=nDegree;i++){st[i]=Array(i+1).fill(0n);for(let j=1;j<=i;j++)st[i][j]=(st[i-1][j-1]||0n)+BigInt(j)*(st[i-1][j]||0n);}
let ap=new Map(),bp=new Map();
for(let i=1;i<=nDegree;i++){
 const c=i===1?add(sub(one,risk),mul(risk,Q(BigInt(nDegree)))):mul(risk,Q((-1n)**BigInt(i+1)*binom(nDegree,i)));
 for(let j=1;j<=i;j++){
   const factor=mon(i-j,0,mul(c,Q(st[i][j])));
   ap=padd(ap,pmul(factor,A[j]));bp=padd(bp,pmul(factor,B[j]));
 }
}
const ab=Q(215n,100n),bb=Q(101n,100n),em=Q(1n,26n);
const upper=new Map(Array.from(bp).map(([k,c])=>{const [i,j]=k.split(",").map(Number);ck(j>=1,"divide by X");return [i+","+(j-1),neg(c)];}));
const minA=certificate(padd(ap,C(neg(ab))),em,one),minB=certificate(padd(bp,C(bb)),em,one),maxB=certificate(upper,em,one);
let best=one;
for(let i=0n;i<1000n;i++){
 const lo=Q(i,1000n),hi=Q(i+1n,1000n),fac=add(sub(one,risk),mul(risk,pow(sub(one,hi),nDegree-1)));
 const scale=mul(Q(13n),lo),p=mul(fac,gt(scale,one)?scale:one);
 ck(ge(p,Q(13n,25n)),"long remainder pointwise polynomial envelope");
 if(gt(best,p))best=p;
}
console.log(JSON.stringify({minA,minB,maxB,envelopeLower:Number(best[0]*1000000n/best[1])/1e6}));

const T0=Q(91939n,1000000n),T1=T0,th=Q(343n,264n),kap=Q(6003n);
const three=Q(3n),four=Q(4n),thetaMinus=sub(th,one),r15=Q(3n,2n);
const alpha=Q(207n,500n),U0=Q(2832n,207n),C0=sub(U0,three);
const capSimple=div(pow(mul(r15,add(U0,one)),4),C0);
function cut(u){return div(pow(u,4),add(add(one,u),add(pow(u,2),pow(u,3))));}
const q0=Q(6927607n,10000000n); ck(gt(div(thetaMinus,th),pow(q0,4))&&gt(cut(q0),T0),"strict BM bound t>.091939");
ck(gt(capSimple,pow(mul(r15,Q(5n)),4)),"maximum at the U0 endpoint");
const Mbase=div(capSimple,mul(mul(Q(24n),th),pow(T0,4)));
const m0=2000000n;
ck(gt(mul(Q(24n*m0),th),div(pow(add(mul(Q(13n),C0),U0),4),C0)),"exact R/C margin implies H/C>13 for m>=2000000");
ck(gt(Q(39n),U0)&&24n*m0>83n**4n,"monotonic aspect envelope and H/A>79");
const budget=Q(7n,4n),hard=Q(51n,104n),Rho=Q(2n,5n),sBound=Q(3n,2n),Hinv=Q(1n,79n);
const mBase=mul(ab,Rho),mSlope=sub(mBase,bb),denMin=add(mBase,mul(mul(mSlope,sBound),Hinv));
ck(gt(zero,mSlope)&&gt(mul(budget,denMin),sBound),"optimized heavy-aspect sum");
ck(gt(mul(ab,sub(Rho,mul(mul(Q(8n,5n),sBound),Hinv))),zero),"denominator positive at h1=s");
let KQ=zero, KQwhere=null;const X=[];
for(let k=0n;k<=3n;k++)for(let j=0n;j<=3n-k;j++){
 const ksum=k===0n?zero:div(add(mul(Q(k),Q(1n,2n)),budget),hard);
 const kmin=mul(two,Q(k));
 for(const ell of k===0n?[zero]:[kmin,ksum]){
  ck(ge(ell,kmin),"heavy sum feasibility");
  const prod=mul(pow(two,Number(j)),k===0n?one:mul(pow(two,Number(k-1n)),sub(ell,mul(two,Q(k-1n)))));
  const U=add(Q(4n-k+j),ell),v=div(pow(mul(r15,add(U,one)),4),prod);
  ck(gt(kap,v),"corner of exact aspect box");
  if(gt(v,KQ))KQ=v,KQwhere=[String(k),String(j),String(ell[0]),String(ell[1])];
  X.push([Number(k),Number(j),Number(v[0]*1000n/v[1])/1000]);
 }
}

const cutoff=div(kap,mul(mul(Q(24n),th),pow(T1,4)));
const baseFloor=Mbase[0]/Mbase[1],floor=cutoff[0]/cutoff[1];
ck(floor>m0,"covers all low m");
const pC=sub(div(Q(3n,2n),T1),one);
const Hcut=add(div(Q(3n,2n),T1),mul(pC,add(mul(add(one,div(Q(3n,2n),alpha)),Q(420n)),div(Q(15n,4n),alpha))));
const ccut=add(sub(Hcut,one),Q(1n,5n));
console.log(JSON.stringify({baseFloor:Number(baseFloor),floor:Number(floor),cOverM:Number(ccut[0]*1000000n/ccut[1])/1e6}));

```

```js
"use strict";
const gcd=(a,b)=>{while(b){const q=a%b;a=b;b=q;}return a;};
const gAll=xs=>xs.reduce(gcd,0);
const sum=xs=>xs.reduce((a,b)=>a+b,0);
const mod=(a,m)=>((a%m)+m)%m;
const w=(x,A)=>sum(x.map((t,j)=>t*A[j]));
const lex=(x,y)=>{for(let j=0;j<x.length;j++)if(x[j]!==y[j])return x[j]-y[j];return 0;};
const key=x=>x.join(",");
function apery(m,A,words=false){
 const a=Array(m).fill(Infinity),b=Array(m).fill(null),v=new Uint8Array(m);
 a[0]=0;if(words)b[0]=A.map(()=>0);
 for(let i=0;i<m;i++){
  let u=-1;for(let r=0;r<m;r++)if(!v[r]&&(u<0||a[r]<a[u]))u=r;
  if(u<0||!Number.isFinite(a[u]))throw Error("non-numerical");
  v[u]=1;
  for(let j=0;j<A.length;j++){
   const t=a[u]+A[j],r=(u+A[j])%m;
   if(t>a[r])continue;
   const x=words?b[u].map((z,k)=>z+(k===j?1:0)):null;
   if(t<a[r]||(words&&lex(x,b[r])<0))a[r]=t,b[r]=x;
  }
 }
 const H=Math.max(...a),W5=4*(H-m+1)-5*(sum(a)/m-(m-1)/2),C=H-m+1,G=sum(a)/m-(m-1)/2;
 return {a,b,H,C,G,W5,W4:3*C-4*G};
}
function direct(m,A,B){
 const seen=new Uint8Array(B+m+1);seen[0]=1;
 for(let x=1;x<seen.length;x++)for(const a of [m,...A])if(x>=a&&seen[x-a]){seen[x]=1;break;}
 const ap=Array(m).fill(Infinity);let g=0,last=-1;
 for(let x=0;x<seen.length;x++)if(seen[x])ap[x%m]=Math.min(ap[x%m],x);else{g++;last=x;}
 if(ap.some(x=>x===Infinity))throw Error("not enough");
 return {ap,C:last+1,G:g};
}
function primitive(m,A){
 if(A.some((a,j)=>a<=m||(j&&A[j-1]===a))||gAll([m,...A])!==1)return false;
 const s=new Uint8Array(A.at(-1)+1);s[0]=1;
 for(let x=0;x<s.length;x++){
  const i=A.indexOf(x);
  if(i>=0){if(s[x])return false;s[x]=1;}
  if(s[x])for(const a of (x===0?[m]:[m,...A]))if(x+a<s.length)s[x+a]=1;
 }
 return true;
}
function minMissing(m,A,orig){
 const D=new Set(orig.b.map(key)),z=new Map();
 for(const x of orig.b)for(let j=0;j<A.length;j++){
  const y=x.map((v,i)=>v+(i===j?1:0)),k=key(y);
  if(D.has(k)||z.has(k))continue;
  if(!y.every((t,i)=>!t||D.has(key(y.map((v,l)=>v-(l===i?1:0))))))continue;
  const t=w(y,A),r=t%m,u=orig.b[r];
  z.set(k,{y,u,t,miss:t-orig.a[r]});
 }
 return [...z.values()].sort((x,y)=>x.t-y.t||lex(x.y,y.y));
}
function analyze(m,A){
 if(!primitive(m,A)||A.some((a,i)=>gAll([m,...A.filter((q,j)=>i!==j)])>1))return null;
 const s=apery(m,A,true),d=A.map((X,i)=>{
  const a=A.filter((_,j)=>i!==j),t=apery(m,a);
  const h=t.H-s.H,g=t.G-s.G;
  const margin=t.C-16*h+20*g;
  const improved=t.a.reduce((n,w,r)=>n+(w>s.a[r]?1:0),0);
  return {X,h,g,C:t.C,G:t.G,W4:t.W4,margin,improved};
 });
 return {m,A,C:s.C,G:s.G,W5:s.W5,d,missing:minMissing(m,A,s)};
}
const ck=(x,s)=>{if(!x)throw Error(s);};
const cases=[[13,[197,198,200,204]],[49,[50,113,172,204]],[81,[1150,1173,1187,1214]],[241,[242,243,244,245]],[293,[294,297,302,309]],[509,[510,526,539,566]],[295,[296,300,327,708]]];
const reports=[];
for(const [m,A] of cases){
 ck(primitive(m,A),"minimal e5");
 const S=apery(m,A,true),t=direct(m,A,S.H),P=A.reduce((s,a)=>s*BigInt(a),1n),r=BigInt(S.H+sum(A)),W=S.a.reduce((s,a)=>s+BigInt(a),0n);
 ck(S.C===t.C&&S.G===t.G&&S.a.every((w,j)=>t.ap[j]===w),"independent exact physical membership");
 const poly=new Map();
 for(const a of S.a)for(let mask=0;mask<16;mask++){
  let y=a,s=1n;for(let j=0;j<4;j++)if(mask&(1<<j))y+=A[j],s=-s;
  poly.set(BigInt(y),(poly.get(BigInt(y))||0n)+s);
 }
 const charges=[...poly].filter(([_,a])=>a!==0n);
 const F=v=>v**3n-charges.reduce((z,[y,c])=>v>y?z+c*(v-y)**3n:z,0n);
 const pts=new Set();
 for(let j=0n;j<=180n;j++)pts.add(j*r/180n);
 for(const [y] of charges)pts.add(y);
 const ptsS=[...pts].filter(a=>0n<=a&&a<=r).sort((a,b)=>a>b?1:a<b?-1:0),v=ptsS.map(F);
 let verified=0;
 for(let j=0;j+1<v.length;j++){
  const a=v[j],b=v[j+1],d=ptsS[j+1]-ptsS[j];
  ck(a>=0n,"missing section measure nonnegative");
  if(a===0n)continue;
  const c=b-a-d**3n;
  ck(c>=0n&&c**3n>=27n*d**3n*a*b,"exact cubic Brunn-Minkowski increment");
  verified++;
 }
 const A0=r**4n-charges.reduce((z,[y,c])=>r>y?z+c*(r-y)**4n:z,0n);
 const A1=4n*r**5n-charges.reduce((z,[y,c])=>r>y?z+c*(4n*(r-y)**5n+5n*y*(r-y)**4n):z,0n);
 const tile=24n*P*BigInt(m),T=4n*BigInt(m*S.H)-5n*W;
 ck(A0===r**4n-tile,"independent four-volume integral");
 ck(A1-4n*r*A0===24n*P*T+36n*P*BigInt(m*sum(A)),"independent first radial moment integral");
 const Bnum=r*(r**4n-tile), Nnum=(24n*P*T+36n*P*BigInt(m*sum(A)));
 // t/(theta-1)=(24 P T+36 P m S)/(R(R^4-24 Pm)).
 if(Nnum<Bnum)ck((r**4n-tile)*Bnum**4n>=r**4n*(Bnum-Nnum)**4n,"exact single-orthant lower bound");
 reports.push({m,H:S.H,W5:S.W5,points:ptsS.length,verified});
}
console.log(JSON.stringify(reports));

```
