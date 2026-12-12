# Five generators: injective physical shells give a_min < 420 m and c < 130,524 m

**Theorem.** A five-generator Wilf counterexample has least nonmultiplicity generator strictly below \(420m\) and conductor strictly below \(130{,}524m\). The generator bound uses the physical covering argument, first-failure cap and actual rank transport; only the conductor corollary uses the signed angular gap. This does not settle the remaining range.

## 1. Setup and unchanged lemmas

Let D be the four-coordinate weighted lexicographic canonical Apéry section. Write m for multiplicity, a_1<...<a_4, A=a_1, S=sum a_i, P=product a_i, H=max_D w, R=max_D |x|. Let tau be the repeated physical endpoint slack averaged over words (summed over orientations). Negativity gives tau<1.5m. Let ell be the minimum physical weight of an absent word. The preceding results, whose hypotheses are unchanged, are:

* First-failed-coordinate averaging gives ell≥A+.4H−1.6tau ([signed-winner proof](README.md), §1).
* Every minimal absence has a disjoint-support true winner; thus there is at most one full-support minimal absence (same companion, §2). This is the only property of canonical ties used in the new shell.
* D+[0,1)^4 is a fundamental tile of lattice determinant m. The [Fu–Xue–Zong proved simplex density](https://epubs.siam.org/doi/10.1137/22M1514155) gives both m≤(H+S)^4/(24 P theta0) and, on replacing the weights by unit rank, m≤(R+4)^4/(24 theta0), theta0=343/264. The unweighted covering does not claim that the same section is a minimum-rank section; lattice coverage and physical containment in the rank simplex suffice.
* If H>5tau then the elementary first-fibre interval-remainder bound gives S/A≤1+[1.5+2.5tau/A]/(207/500) (same companion, §3, before substituting A>m).
* For R≥2, the standard full rank ball cannot be an actual canonical section, proved by small-rank residue rigidity and full-support uniqueness ([rank-hole and transport lemmas](rank-hole-transport.md), §1). It gives rank head tau_R≥R/m. If h is the minimum absent rank then h≥1+.4R−1.6tau_R, and for any integer 3≤L<h the exact missing-side rank charge gives tau_R≥(binom(L,3)−1)(h−L)/m. The exact physical paid-transport inequalities from that same note are
    Delta=a_4−A ≤ tau/[rho−tau(R+1)/A] if the denominator is positive,
    rho≥.4−1.6tau/H,
    A ≤ R Delta + tau/tau_R.
  Negative D has R≥2; the R=1 e=m=5 case is directly nonnegative.

No polynomial/moment aspect certificate or Friedrichs e=4 theorem is required in the new generator bound.

## 2. New injection: count each large-coordinate shell using the same cheap axis

Fix a real L with S−A<L<H, and suppose 2(H−L)>H+A. Define Q_i by looking for full-support integer words of weight in the strict/lower, weak/upper shell (H,H+A] whose ith coordinate contribution is at least H−L. The Q_i are disjoint: two such dominant coordinates would have total at least 2(H−L)>H+A. The following lower bound holds for each:

    # Q_i >= N=(L−(S−A))^3 / (6 product_{j>1} a_j).         (1)

For the cheap direction i=1, choose positive integer coordinates (x_2,x_3,x_4) with physical weight p≤L. Then choose the smallest positive x_1 with p+A x_1>H; this is in the shell and the first-coordinate load exceeds H−L. The ordinary floor-cube volume count of that positive 3D simplex is at least N: for a nonnegative real vector with weighted sum ≤L−(S−A), round each noncheap coordinate by floor+1, costing at most S−A. Each integer projection has preimage volume at most one.

For i>1, choose the *same* noncheap three coordinates, but on coordinate i use the shifted rule
    x_i=ceil((H−L)/a_i)+floor(u_i);
    x_j=1+floor(u_j) for j>1 and j≠i,
with u in the same residual weighted simplex. Thus a_i x_i≥H−L, and the total weight of these three noncheap coordinates is at most H−L+(S−A)+[L−(S−A)]=H. Finish by the cheapest positive increment x_1 as in the preceding case. The result is again in the actual shell and distinct for each dedicated noncheap integer projection. This proves (1) for all axes without assuming comparable projected spacings, using angular smoothing, or asking one outside step to have weight less than another.

An earlier weaker attempt instead fixed the three coordinates outside i, rounded along i, and corrected an overshoot by replacing one i unit with one cheap unit. Its two-to-one loss is genuine: for S=<293,294,297,302,309> with H=6151, (1,1,1,18) of weight 6455 rounds to (2,1,1,17) of weight 6440, which also arises from the uncorrected projection (2,1,1). This does not refute the new injective construction because that construction uses the same noncheap projection for every orientation.

## 3. Use actual missing parents and pay them exactly by oriented fibres

All shell words are absent, and all four immediate predecessors have physical weight ≤H (the minimum step is A). Except for the single optional full-support minimal absence across the **disjoint** Q_i, each shell word has at least one missing predecessor. Pick one. A missing predecessor x of a word in Q_i has physical other-coordinate load at most L+A. At most four distinct chosen shell words can share a fixed parent, for each orientation. Thus at least (sum_i #Q_i−1)/4 distinct (parent,orientation) incidences occur.

For a missing cap word x, let q_i(x) be the first missing exponent of its i-fibre. When q_i=k>0, the true endpoint at k−1 contributes
    k(H−w(first missing)+a_i)
to the repeated physical head charge. This is at least a_i k times the number of missing cap words in that fibre. When k=0 the same lower bound is zero and no true section is assumed on the fibre. Summing over these distinct oriented fibres yields the exact one-sided payment

    m tau >= sum_{x missing, w(x)≤H} sum_i a_i q_i(x).      (2)

For the marked orientations above, the first missing word has physical weight ≥ell and the other load ≤L+A, so a_i q_i(x)≥ell−L−A. If B=ell−L−A>0, (1)–(2) give

    tau ≥ (B/m)(N−1/4),
    tau/A ≥ 4 theta0 (1−1/(4N)) B (L−(S−A))^3/(H+S)^4.    (3)

In the second inequality use m≤(H+S)^4/(24P theta0) and product_{j>1}a_j=P/A. No relaxed downset is being treated as a complete set of residues.

## 4. Explicit contradiction for A≥420m

If A≥420m then H>5tau. Write u=S/A and z=H/A. The basic aspect inequality gives

    u ≤ U=1+[1.5+3.75/420]/(207/500) = 4.644755003... .

### Branch z≥43

Set L=(8/25)H. The disjointness condition holds, and by first failure,
    B≥ .08H−1.6tau ≥ .08H−(2.4/420)A >0.
By arithmetic–geometric mean,
    product_{j>1} a_j ≤ [A(U−1)/3]^3,
so
    N ≥ N0(z)=((8/25)z−(U−1))^3 / [6((U−1)/3)^3].
Insert these bounds in (3):
    tau/A ≥ 4 theta0 (1−1/(4N0(z)))
              (.08−2.4/(420 z)) (.32−(U−1)/z)^3
              /(1+U/z)^4.
Every factor is nonnegative and nondecreasing for z≥43, with the denominator's reciprocal also nondecreasing. Exact fractions at z=43 give N0≈96.1915 and the right side ≥.0035754049806>1.5/420. This contradicts negative tau.

### Branch z<43

Then R≤42. Put M_R=min(binom(R+4,4),floor((R+4)^4/(24 theta0))). For every R in 2..42 define h0=1+ceil(2R/5). If tau_R<.01, the first-failure rank bound implies h≥h0: the fractional grid of .4R comes in fifths, and the loss 1.6 tau_R<.016 cannot cross the next integer. If tau_R≥.01 instead no refinement is needed. Thus the following fully explicit conservative lower bound holds:

    tau_R ≥ beta_R = min(.01, max(R, max_{3≤L<h0}[(binom(L,3)−1)(h0−L)])/M_R).

This is the exact rank-hole charge on the same actual canonical D, with no data-driven fit. Paid endpoint transport then gives
    Delta/m ≤ 1.5/[.4−(2.4+1.5(R+1))/420],
and A≤R Delta+tau/tau_R. The denominator is positive for all 41 ranks; exact fractions show
    A/m ≤ max_{2≤R≤42} [R*1.5/(.4−(2.4+1.5(R+1))/420)+1.5/beta_R]
        < 411.722 < 420.
The worst checked rank is 42. This closes the other branch.

Hence A<420m. To obtain the conductor, if H≤7.5m it is immediate; otherwise the basic physical aspect inequality applies and gives S/m<(1+1.5/(207/500))*420+3.75/(207/500). The previous strictly positive signed angular gap t>.0221 gives
    H/m < 1.5/.0221 + (1.5/.0221−1) S/m.
Since m≥5, c/m=H/m−1+1/m<130523.319287, hence c<130524m.

## 5. Reproducibility

The first code block checks all threshold fractions exactly by BigInt. The second independently checks four actual embedding-dimension-five semigroups by shortest residues and direct membership before counting literal shell words and selected actual missing parents. The largest control is <241,242,243,244,245> (H=14700, W5=21240), with dominant shell sizes 969,969,1140,1140 and 4,218 distinct true oriented paid parents. A broad-aspect positive control <295,296,300,327,708> has shell counts 0,1,1,6; it confirms injection and charge without a near-equal-weight assumption, not the strict numerical large-H/A condition. Run `node check_transverse_constants.js` and `node check_transverse_controls.js`. Their role is numerical audit and actual incidence controls, not an exhaustive e=5 search or a replacement for the proof.

```js

const ck=(v,s)=>{if(!v)throw Error(s);};
function g(a,b){if(a<0n)a=-a;while(b){[a,b]=[b,a%b];}return a;}
function q(a,b=1n){if(b<0n){a=-a;b=-b;}const z=g(a,b);return [a/z,b/z];}
const add=(a,b)=>q(a[0]*b[1]+a[1]*b[0],a[1]*b[1]),neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>q(a[0]*b[1],a[1]*b[0]),pow=(a,j)=>q(a[0]**BigInt(j),a[1]**BigInt(j));
const gt=(a,b)=>a[0]*b[1]>b[0]*a[1],le=(a,b)=>!gt(a,b),maximum=(a,b)=>gt(a,b)?a:b,minimum=(a,b)=>le(a,b)?a:b,one=q(1n);
function C(n,k){if(n<k)return 0n;let r=1n;for(let j=1n;j<=k;j++)r=r*(n-j+1n)/j;return r;}
const M=q(420n), s=q(3n,2n),alpha=q(207n,500n),th=q(343n,264n);
const cut=43n,H0=q(cut),U=add(one,div(add(s,div(q(15n,4n),M)),alpha)),U3=sub(U,one);
const N=div(pow(sub(mul(q(8n,25n),H0),U3),3),mul(q(6n),pow(div(U3,q(3n)),3)));
ck(gt(N,q(1n,4n))&&gt(mul(q(9n,25n),H0),one),"actual shell disjoint-dominance domain");
const geometric=mul(mul(mul(th,q(4n)),sub(one,div(q(1n,4n),N))),div(
 mul(sub(q(2n,25n),div(q(12n,5n),mul(M,H0))),pow(sub(q(8n,25n),div(U3,H0)),3)),
 pow(add(one,div(U,H0)),4)));
ck(gt(geometric,div(s,M)),"high-H/A transverse shell contradicts negative tau");
let peak=q(0n),where=0;
for(let r=2n;r<cut;r++){
 const cover=div(pow(q(r+4n),4),mul(q(24n),th));const cb=cover[0]/cover[1];const wc=C(r+4n,4n),bin=cb<wc?cb:wc,hmin=1n+(2n*r+4n)/5n;let lo=q(r,bin);
 for(let L=3n;L<hmin;L++) lo=maximum(lo,q((C(L,3n)-1n)*(hmin-L),bin));
 lo=minimum(lo,q(1n,100n));
 const den=sub(q(2n,5n),div(add(q(12n,5n),mul(s,q(r+1n))),M));
 ck(gt(den,q(0n)),"positive span denominator");
 const bound=add(div(mul(q(r),s),den),div(s,lo));
 ck(gt(M,bound),"low-H/A exact rank-specific paid transport");
 if(gt(bound,peak))peak=bound,where=Number(r);
}
const t=q(221n,10000n),k=sub(div(s,t),one);
const hh=add(div(s,t),mul(k,add(mul(add(one,div(s,alpha)),M),div(q(15n,4n),alpha))));
ck(gt(q(130524n),add(sub(hh,one),q(1n,5n))),"linear conductor with m>=5");
const fixed=(z,k)=>Number(z[0]*10n**BigInt(k)/z[1])/10**k;
console.log(JSON.stringify({U:fixed(U,9),N:fixed(N,9),shellTauA:fixed(geometric,12),worstSmallA:fixed(peak,9),where,conductorOverM:fixed(add(sub(hh,one),q(1n,5n)),9)}));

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
const ck=(b,s)=>{if(!b)throw Error(s);};
const tests=[[241,[242,243,244,245]],[293,[294,297,302,309]],[509,[510,526,539,566]],[295,[296,300,327,708]]];
const reports=[];
for(const [m,A] of tests){
 ck(primitive(m,A),"genuine e5");
 const S=apery(m,A,true),B=direct(m,A,S.H),D=new Set(S.b.map(key)),H=S.H,L=8*H/25;
 ck(S.C===B.C&&S.G===B.G&&B.ap.every((o,j)=>o===S.a[j]),"independent membership");
 ck(2*(H-L)>H+A[0],"literal dominance separation");
 const non=[1,2,3],N=Math.max(0,L-sum(A.slice(1)))**3/(6*A[1]*A[2]*A[3]);
 let all=new Set(),optional=0,edgeCharge=0,actualParents=0,byAxis=[];
 const heads=A.map((_,i)=>new Map());
 for(const x of S.b)for(let i=0;i<4;i++){
  const k=key(x.map((v,j)=>i===j?0:v)),old=heads[i].get(k);
  if(!old||old[i]<x[i])heads[i].set(k,x);
 }
 for(let i=0;i<4;i++){
  const out=[];
  const ranges=(j,r,path)=>{
   if(j===non.length){
    const x=[0,...path];x[0]=Math.floor((H-w(x,A))/A[0])+1;
    out.push(x);return;
   }
   const k=non[j],lo=k===i?Math.max(1,Math.ceil((H-L)/A[k])):1;
   for(let v=lo;v*A[k]<=r;v++)ranges(j+1,r-v*A[k],[...path,v]);
  };
  ranges(0,i===0?L:H,[]);
  ck(out.length>=N,"declared simplex lower bound");
  const seen=new Set(),byFibre=new Map();
  for(const x of out){
   ck(w(x,A)>H&&w(x,A)<=H+A[0]&&x[i]*A[i]>=H-L,"literal cheap-axis terminal word");
   ck(!all.has(key(x)),"disjoint dominant-coordinate shells");
   all.add(key(x));
   const p=x.map((_,j)=>x.map((v,k)=>v-(j===k?1:0))).find(y=>!D.has(key(y)));
   if(!p){optional++;continue;}
   ck(w(p,A)<=H&&w(p,A)-A[i]*p[i]<=L+A[0],"literal missing parent");
   if(seen.has(key(p)))continue;seen.add(key(p));
   const f=key(p.map((v,k)=>i===k?0:v)),head=heads[i].get(f),qi=head?head[i]+1:0;
   ck(qi<=p[i],"literal first missing exponent");
   edgeCharge+=A[i]*qi;byFibre.set(f,(byFibre.get(f)||0)+1);
  }
  for(const [k,n] of byFibre){
   const head=heads[i].get(k);
   if(head)ck(A[i]*(head[i]+1)*n<=(head[i]+1)*(H-w(head,A)),"weighted missing-side payment");
  }
  actualParents+=seen.size;byAxis.push(out.length);
 }
 ck(optional<=1&&4*actualParents>=all.size-1,"true parent capacity and one optional full-support obstruction");
 let T=0;
 for(const x of S.b)for(let i=0;i<4;i++)T+=H-w(heads[i].get(key(x.map((v,j)=>j===i?0:v))),A);
 ck(T>=edgeCharge,"bounded true endpoint charge");
 reports.push({m,A,H,W5:S.W5,N,byAxis,optional,actualParents,edgeCharge,T});
}
console.log(JSON.stringify(reports));

```
