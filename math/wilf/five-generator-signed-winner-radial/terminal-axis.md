# Five generators: terminal-axis rank profiles reduce c below 18,706 m

**Theorem.** For a five-generator Wilf counterexample, the least nonmultiplicity generator satisfies \(A<262m\), and the conductor satisfies \(c<18{,}706m\). These are finite reductions, not a proof of the remaining case.

Use the [physical shell](linear-conductor.md), [rank-hole payments](rank-hole-transport.md), [elementary physical aspect bound](README.md), and [missing-section inequality](missing-sections.md). The proof keeps the first-axis head charge separate and uses the actual highest-rank projection.

## 1. Pay only by the head orientations that actually make the transfer

Use D, physical maximum H, true maximum rank R, least generator A, spread Delta=a_4−A, physical repeated head means tau and h_1=E delta_1, and rho=E L_1/H for first-fibre length. Then
    rho=.4+(.4tau−2h_1)/H≥.4−2h_1/(AR).
For fixed j>1 and difference d=a_j−A>0, good first-axis fibres have positive length and endpoint slack <d. Their predecessors after removing one first unit are distinct actual blocked j-edges, each of slack at least A. The good mass is ≥rho−h_1/d, since the bad high-slack mass is bounded with h_1, not tau. Each such fibre has at most R+1 words. Since only j-edges are charged, their cost cannot use the first-axis part:
    tau−h_1≥A(rho−h_1/d)/(R+1).
Set x=tau/A. If .4>(R+1)x, then
    d≤ h_1/[.4−(R+1)x+(h_1/A)(R+1−2/R)].
The denominator is positive throughout 0≤h_1≤tau, and the ratio is increasing in h_1 by differentiating the affine denominator. Thus the same bound applies to the full spread:
    Delta≤tau/(.4−2tau/(AR)).                              (1)
If h_1=0 the preliminary inequality already rules out any d>0 under this denominator condition; no division by h_1 is used. This is stronger than charging all slack simultaneously as if it were in each orientation.

## 2. Exploit exact occupation of the heaviest axis in the true top rank

Let b=R−K with K=max{x_4:x∈D, |x|=R}, and let h be the first absent rank. The true physical H satisfies H≥AR+Delta K. An actual fibre endpoint at rank s<R has slack at least
    A(R−s)+Delta(K−s)≥[A−(b−1)Delta](R−s).
For endpoints at s=R the needed lower bound is zero. Hence for the true rank endpoint mean tau_R>0,
    A ≤ max(0,b−1) Delta + tau/tau_R.                      (2)
This improves the former R Delta term. For the same actual b, every rank-R word whose fourth coordinate exceeds K is absent. Group by the sum v of its first three coordinates, so 0≤v<b and stock binom(v+2,2). On the fourth fibre the first missing exponent q_4 is at least max(0,h−v): the other load is v, and no word with degree <h is missing. The exact missing-side rank payment gives
    m tau_R ≥ P(R,b,h)
             = sum_{v=0}^{min(b−1,h−1)} (h−v) binom(v+2,2). (3)
The sum is zero when b=0. This prices the actual top cap, not a presumed occupied projection or a postulated rank profile.

The earlier rank charges also give
    m tau_R≥B(R,h)
      = max(h(R−h+1), max_{3≤L<h} (binom(L,3)−1)(h−L)).
Use the true volume cap M_R=min(binom(R+4,4), floor((R+4)^4/(24 theta0))), theta0=343/264. For tau_R<.1, h≥h0=1+ceil(2R/5), since first-failure averaging gives h≥1+.4R−1.6tau_R and .4R has fractional spacing in fifths. If tau_R≥.1 there is no need for this rank inference. Thus
    tau_R≥ min(.1, min_{h0≤h≤R} max(B(R,h),P(R,b,h))/M_R).
There is an independent large-rank improvement from Brunn–Minkowski on the genuine fundamental tile with *unit physical weights*. Since it is a downset of maximum rank R, its normalized parameter is (tau_R+6)/(R+4), regardless of how its original weighted comparisons chose it. The same simplex covering bound yields tau_R>.091939(R+4)−6. Take beta(R,b) as the maximum of the two explicit lower bounds. This uses real residue completeness, not a minimum-rank tie rule for the actual section.

## 3. Exact contradiction at 262m

Assume A≥262m. The basic physical comparison gives U=S/A≤1+[1.5+3.75/262]/(207/500). Split at H/A=65.

* If H/A≥65, use the already proved injective transverse-shell inequality with L=(63/200)H. At z=H/A=65, define N0=[(.315)z−(U−1)]^3/[6((U−1)/3)^3]. The same monotone shell coefficient gives
    tau/A ≥ 4 theta0 (1−1/(4N0)) (.085−2.4/(262 z))
                         (.315−(U−1)/z)^3/(1+U/z)^4
           > .005787614035 >1.5/262 .
  Each factor is valid and nondecreasing above 65, and the dominant shells are disjoint by 2(H−L)>H+A. The shell coefficient rejects negative tau.
* Otherwise R≤64. The condition for (1) holds uniformly since (R+1)tau/A≤65*1.5/262<.4. Substitute (1) into (2) with beta(R,b) from §2:
    A/m ≤ max(0,b−1)*1.5/[.4−3/(262R)]+1.5/beta(R,b).
  Exact rational replay for all 2≤R≤64 and 0≤b≤R, 2,142 pairs, gives maximum <261.260052 at (R,b)=(61,61), contrary to A≥262m. The finite h and L loops use all eligible integers and are conservative relaxations of genuine charges, rather than a finite search for semigroups.

The conductor is immediate if H≤7.5m. Otherwise H>5tau and the basic aspect inequality implies S/m<(1+1.5/(207/500))262+3.75/(207/500). With physical t>.091939, H/m<1.5/.091939+(1.5/.091939−1)S/m. Since m≥5, c/m<18705.122119<18706.

## 4. Replay

The first script checks the rational shell, the branch denominators, every rank/terminal parameter and the conductor constant exactly. The second uses actual canonical words from seven e=5 semigroups, independently checks Apéry weights by direct physical membership, and replays the top-cap term on 826 actual absent rank-R words and the short physical transport on 30 actual paid j-edges. It includes cases with b=0 and b=R, and does not treat either as impossible. Run `node check_terminal_axis_constants.js` and `node check_terminal_axis_controls.js`.

```js

const ck=(v,s)=>{if(!v)throw Error(s);};
function g(a,b){if(a<0n)a=-a;while(b){[a,b]=[b,a%b];}return a;}
function q(a,b=1n){if(b<0n){a=-a;b=-b;}const z=g(a,b);return [a/z,b/z];}
const add=(a,b)=>q(a[0]*b[1]+a[1]*b[0],a[1]*b[1]),neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>q(a[0]*b[1],a[1]*b[0]),pow=(a,j)=>q(a[0]**BigInt(j),a[1]**BigInt(j));
const gt=(a,b)=>a[0]*b[1]>b[0]*a[1],le=(a,b)=>!gt(a,b),maximum=(a,b)=>gt(a,b)?a:b,minimum=(a,b)=>le(a,b)?a:b,one=q(1n);
function C(n,k){if(n<k)return 0n;let r=1n;for(let j=1n;j<=k;j++)r=r*(n-j+1n)/j;return r;}
const M=q(262n), s=q(3n,2n),alpha=q(207n,500n),th=q(343n,264n);
const cut=65n,H0=q(cut),U=add(one,div(add(s,div(q(15n,4n),M)),alpha)),U3=sub(U,one);
const N=div(pow(sub(mul(q(63n,200n),H0),U3),3),mul(q(6n),pow(div(U3,q(3n)),3)));
ck(gt(N,q(1n,4n))&&gt(mul(q(37n,100n),H0),one),"actual shell disjoint-dominance domain");
const geometric=mul(mul(mul(th,q(4n)),sub(one,div(q(1n,4n),N))),div(
 mul(sub(q(17n,200n),div(q(12n,5n),mul(M,H0))),pow(sub(q(63n,200n),div(U3,H0)),3)),
 pow(add(one,div(U,H0)),4)));
ck(gt(geometric,div(s,M)),"high-H/A transverse shell contradicts negative tau");

function max(a,b){return gt(a,b)?a:b;}
function min(a,b){return gt(a,b)?b:a;}
let peak=q(0n),worst=null,pairs=0;
const t=q(91939n,1000000n);
for(let r=2n;r<cut;r++){
 const cover=div(pow(q(r+4n),4),mul(q(24n),th));const cb=cover[0]/cover[1],wc=C(r+4n,4n),bin=cb<wc?cb:wc;
 const hmin=1n+(2n*r+4n)/5n;
 ck(gt(q(2n,5n),div(mul(s,q(r+1n)),M)),"paid head allocation's monotone denominator");
 const den=sub(q(2n,5n),div(q(3n),mul(q(r),M)));
 const rr=sub(mul(t,q(r+4n)),q(6n));
 const patterns=[];
 for(let h=hmin;h<=r;h++){
  let a=h*(r-h+1n);
  for(let L=3n;L<h;L++){const p=(C(L,3n)-1n)*(h-L);if(p>a)a=p;}
  const top=[0n];
  for(let b=1n;b<=r;b++)top.push(top.at(-1)+(b<=h?(h-b+1n)*C(b+1n,2n):0n));
  patterns.push({a,top});
 }
 for(let b=0n;b<=r;b++){
  let core=null;
  for(const {a,top} of patterns){const L=a>top[Number(b)]?a:top[Number(b)];if(core===null||L<core)core=L;}
  const tauR=max(rr,min(q(1n,10n),q(core,bin)));
  ck(gt(tauR,q(0n)),"positive rank charge");
  const bound=add(div(mul(q(b>0n?b-1n:0n),s),den),div(s,tauR));
  ck(gt(M,bound),"low-H/A exact rank/terminal-axis paid transport");pairs++;
  if(gt(bound,peak))peak=bound,worst={r:Number(r),b:Number(b)};
 }
}
const k=sub(div(s,t),one);
const hh=add(div(s,t),mul(k,add(mul(add(one,div(s,alpha)),M),div(q(15n,4n),alpha))));
ck(gt(q(18706n),add(sub(hh,one),q(1n,5n))),"linear conductor with m>=5");
const fixed=(z,k)=>Number(z[0]*10n**BigInt(k)/z[1])/10**k;
console.log(JSON.stringify({U:fixed(U,9),N:fixed(N,9),shellTauA:fixed(geometric,12),worstSmallA:fixed(peak,9),pairs,worst,conductorOverM:fixed(add(sub(hh,one),q(1n,5n)),9)}));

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
let nTerminal=0,nPaid=0;
const rows=[];
for(const [m,A] of cases){
 ck(primitive(m,A),"literal e5");
 const S=apery(m,A,true),v=direct(m,A,S.H),z=minMissing(m,A,S),D=new Set(S.b.map(key));
 ck(S.C===v.C&&S.G===v.G&&v.ap.every((a,j)=>a===S.a[j]),"dual physical verification");
 const R=Math.max(...S.b.map(sum)),K=Math.max(...S.b.filter(x=>sum(x)===R).map(x=>x[3])),b=R-K,h=Math.min(...z.map(x=>sum(x.y)));
 const heads=A.map((_,i)=>new Map());
 for(const x of S.b)for(let i=0;i<4;i++){
  const k=key(x.map((v,j)=>j===i?0:v)),old=heads[i].get(k);
  if(!old||old[i]<x[i])heads[i].set(k,x);
 }
 let T=0,TR=0,Ty=A.map(()=>0),massL=0;
 for(const x of S.b)for(let i=0;i<4;i++){
  const y=heads[i].get(key(x.map((v,j)=>j===i?0:v))), d=S.H-w(y,A),dr=R-sum(y);
  ck(d>=(A[0]-(b-1)*(A[3]-A[0]))*dr,"exact terminal-axis physical head");
  if(i===0)massL+=A[0]*y[0];
  T+=d;TR+=dr;Ty[i]+=d;
 }
 let sumq=0,sumFloor=0,count=0;
 for(let s=0;s<b;s++)for(let u=0;u<=s;u++)for(let v=0;v<=s-u;v++){
  const x=[u,v,s-u-v,R-s],x0=[u,v,s-u-v,0],f=heads[3].get(key(x0)),q=f?f[3]+1:0;
  ck(!D.has(key(x))&&q>=Math.max(0,h-s),"actual missing top cap and paid terminal prefix");
  sumq+=q;sumFloor+=Math.max(0,h-s);count++;
 }
 ck(TR>=sumq&&sumq>=sumFloor,"literal orientation-local paid rank charge");nTerminal+=count;
 let flow=[];
 for(let j=1;j<4;j++){
  const d=A[j]-A[0];let good=0;
  for(const u of heads[0].values())if(u[0]>0&&S.H-w(u,A)<d){
   const p=u.slice();p[0]--;const q=p.slice();q[j]++;
   ck(w(q,A)>S.H&&heads[j].get(key(p.map((v,l)=>l===j?0:v))).every((v,l)=>v===p[l]),"literal disjoint good-fibre transition");
   good++;
  }
  ck(Ty[j]>=A[0]*good&&(T-Ty[0])>=A[0]*good,"pay j separately from the first-axis head");
  ck(good*(R+1)*d*S.H>=d*massL-Ty[0]*S.H,"rank-fibre mass after actual first-axis head");
  flow.push(good);nPaid+=good;
 }
 rows.push({m,R,h,b,K,rankT:TR,topMissing:count,topPayment:sumq,flows:flow});
}
console.log(JSON.stringify({nTerminal,nPaid,rows}));

```
