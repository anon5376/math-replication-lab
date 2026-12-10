# Actual tail-fibre factorial moments: four-generator multiplicity at most 20,982

**Prior work and scope.** Luke Friedrichs posted a [Lean 4 proof of the full four-generator case](https://delphi.science/r/palomar/PALOMAR-2026-12-03-000023) on December 3, 2026. Its [pinned theorem](https://github.com/LckyLke/wilf-four/blob/0566191b81ccbfe851b21a0706d9224ff54cf76f/Wilf/WilfFourAll.lean) proves the standard conductor inequality; the [pinned build and axiom audit](https://github.com/LckyLke/wilf-four/actions/runs/46541071173) passed. The independent argument below gives a weaker bound and is retained for its method, not as a remaining four-generator search. General Wilf is not proved here.

**Theorem.** Every negative-W semigroup of embedding dimension four has $m\le20,982$.

This is an actual inter-height identity on translated true Apéry tails. It avoids treating cheap-fibre lengths as unrelated level marginals; that relaxation loses the main benefit. The proof uses the exact head, centroid and covering identities in the [radial moment bound](radial-moment.md), and the actual parent-edge angular tail lemma in the [paid angular bound](paid-angular.md). Here the necessary normalized values are $t>.0698074$, $\theta\ge25/18$, and $S/a_1<1707/207$.

## 1. Exact moment identities from all translated true tails

Let $A=a_1$, $C=a_3$, $S=\sum a_i$, $P=\prod a_i$, $H=c+m-1$, and $T=m(W+m-1)\le m(m-2)$. Write $D$ for the canonical hereditary Apéry section, $R=H+S$, $\theta=R^3/(6Pm)$ for its actual simplex covering factor, and $t=(T/m+S)/R$. Denote actual fibre endpoint slacks in physical units by $\delta_j$. For a uniform true word set $i=x_1$, $b=b_1(x)$ for the maximum exponent along that word's first fibre, $\epsilon=A/H$, $X=\epsilon i$, $Z=\epsilon b$, $\rho=\mathbb E Z$, and
$$d(x)=(\delta_2+\delta_3-3\delta_1)/H.$$

Fix $k\ge1$. The true upper tail $\{x\in D:x_1\ge k\}-k e_1$ is a hereditary section in budget $H-Ak$. Its actual endpoint slacks, for all three axes, are the corresponding original endpoint slacks: the outer endpoint on a first fibre is unchanged before translation, and the other two fibres lie in fixed first-coordinate slices. The same head identity as for $D$ therefore gives
$$\sum_{x_1\ge k}\left[4(H-w(x))-(H-Ak)\right]
 =\sum_{x_1\ge k}(\delta_1+\delta_2+\delta_3).$$
Multiply by $\binom{k-1}{p-1}$ and sum over $k\ge1$, for an integer $p\ge1$. On a word with first exponent $i$, the cumulative two coefficients are $\binom{i}{p}$ and $\sum_{k=1}^i k\binom{k-1}{p-1}=p\binom{i+1}{p+1}$. Along a first fibre $H-w(x)=\delta_1+A(b-i)$ and $i$ is uniform on $0,\dots,b$. Apply
$$\sum_{i=0}^{b}\binom{i}{p}=\binom{b+1}{p+1},\quad
 \sum_{i=0}^{b}(b-i)\binom{i}{p}=\binom{b+1}{p+2},\quad
 \sum_{i=0}^{b}\binom{i+1}{p+1}=\binom{b+2}{p+2}.$$
The result after dividing the fibre cardinalities is
$$
 A\frac{p+4}{p+2}\mathbb E\binom b{p+1}
 =\frac{H-Ap}{p+1}\mathbb E\binom b p+
 \mathbb E\left[\binom i p(\delta_2+\delta_3-3\delta_1)\right].
$$
Put $F_p(z)=\prod_{j=0}^{p-1}(z-j\epsilon)$. In normalized form,
$$
 \mathbb E F_{p+1}(Z)
 =\frac{p+2}{p+4}\left[(1-p\epsilon)\mathbb E F_p(Z)+(p+1)\mathbb E(F_p(X)d(x))\right].
 \tag{1}
$$
This is exact for every $p$. The signed head combination does not mean a negative physical edge cost: it arose from the subtraction of the actual first-fibre term and will be handled as a signed expectation.

## 2. The 10th-degree normalized remainder envelope

It suffices to consider $m\ge20000$. The covering inequality, $C/A<1293/207$, and $S/C\le3$ give $H/C>13$, with exact cube check at $m=20000$. Ordinary rank counting gives $H/m>46$ since $(6m)^{1/3}>49$ and $a_1>m$.

Take any other generator $\gamma=a_j/m\ge2G$ with $G=A/m$. On each true 1-fibre the physical slack remainders modulo $\gamma$ are sampled at step $G$. Write $g=G/\gamma\le1/2$, $h=H/(m\gamma)>13$, and $\ell=Ab/(m\gamma)$. Extend the original samples by uniform forward shifts in $[0,g]$ to form a continuous interval of length $\ell+g$ in units of this modulus. The resulting continuous mean can exceed the discrete mean by at most $g/2$. When $\ell+g\le1$, the short-interval remainder lemma therefore bounds the discrete mean below by $\ell/2$. Otherwise the bound is
$$f(\ell)=\frac{1-g}{2}-\frac{1}{8(\ell+g)}.$$
Indeed, for length $(q+r)$ in a unit period the exact least continuous mean is at least $(q+r^2)/(2(q+r))$; use $r(1-r)\le1/4$.

Set $p(z)=z/10+(9/10)(1-(1-z)^{10})$ and $z=\ell/h=Z$. We claim that the true discrete mean on the fibre, in units of $\gamma$, is at least $f(h)p(z)$. For $\ell+g\le1$, use $f(h)\le1/2$, $p(z)\le(91/10)z$, and $h>13$. For the other range,
$$
 f(\ell)-f(h)p(z)
 =(1-z)\left[f(h)\left(\frac1{10}+\frac9{10}(1-z)^9\right)
             -\frac{h}{8(\ell+g)(h+g)}\right].
$$
Here $h/[8(h+g)f(h)]\le13/25$, since $h>13$, $g\le1/2$ and $f(h)\ge25/104$. On each of 1,000 rational grid intervals, the integer verifier uses the upper endpoint in the decreasing factor $(1-z)^9$ and the lower endpoint in the increasing factor $\max(1,13z)$. Their product with the constant term exceeds $13/25$ throughout $[0,1]$. Since $\ell+g\ge\max(1,13z)$, the claim follows. Restoring units gives
$$h_j\ \ge\ \left(\frac{51}{104}\gamma-\frac G2\right)\mathbb E p(Z),\qquad
 h_j=\mathbb E\delta_j/m.$$

## 3. Keep the signed moment kernel together

For the polynomial $p$, use (1) to write
$$
 \mathbb E p(Z)=a(\epsilon)\rho+\mathbb E[q(\epsilon,X)d(x)].
$$
Both polynomials are generated symbolically with exact rationals by the verifier: recursively generate the coefficient of $\rho$ and the single head kernel in (1), and change from ordinary powers to falling factorials by
$$ Z^j=\sum_{k=0}^j \left\{\begin{matrix}j\\k\end{matrix}\right\}\epsilon^{j-k}F_k(Z)$$
(the braces are Stirling numbers of the second kind). Keeping the single kernel, instead of bounding moments independently, retains its cancellation. On the rectangle $0\le\epsilon\le1/26,0\le X\le1$, the exact bounds are
$$a(\epsilon)\ge1.807,\qquad -1.01\le q(\epsilon,X)\le0.$$
The verifier converts each rational polynomial to Bernstein form on this rectangle. Nonnegative Bernstein coefficients certify the bounds; it bisects by exact de Casteljau subdivision if needed. $a-1.807$ and $-q/X$ each close directly, and $q+1.01$ takes 23 nodes, maximum depth six. The factor $X$ is exact in $q$, so the division does not lose a boundary condition.

Write $e=T/(mH)\le1/46$ and $x=\mathbb E\delta_1/H\in[0,e]$. The exact fibre mean is $\rho=1/2+e/2-2x$. The kernel inequality gives
$$\mathbb E p(Z)\ge D(x):=1.807(1/2+e/2-2x)-1.01(e-x).$$
The $-3\delta_1/H$ part can only improve this lower bound because the kernel is nonpositive. The endpoint $D(e)>0$, and $(e-x)/D(x)$ is decreasing in $x$ (its derivative has numerator $-D(e)$). Dividing the sum of the large-generator remainder estimates by $G\mathbb E p(Z)$ yields
$$\sum_{\gamma_j/G\ge2}\left(\frac{51}{104}\frac{\gamma_j}{G}-\frac12\right)
 \le\frac{s-h_1}{G\mathbb E p(Z)}\le\frac{s}{G D(0)}<1.11,$$
where $s=T/m^2<1$, $G>1$, and the last numeric check uses $e\le1/46$. If neither competing ratio is at least 2, no small-$\epsilon$ estimate is needed, and the following bounds are immediate by the same corner count.

If just one ratio is at least 2, it is bounded by $(.5+1.11)/(51/104)$. If both are, their sum is bounded by $(1+1.11)/(51/104)$. As in the paid angular bound, check the rectangle corners of $(2+r_2+r_3)/(r_2 r_3)^{1/3}$ (or use $r_2r_3\ge2(r_2+r_3-2)$ in the both-large case). The exact resulting comparisons are
$$ (S+T/m)/P^{1/3}<4.228,\qquad C/S<5/8. \tag{2}$$

## 4. Apply the actual paid angular identity with the improved constants

For completeness, the angular tail lemma uses the real normalized radial extent $r(\omega)$ of $D+[0,1)^3$, with $u=(1-t)/2\le r\le1$. An angular direction missing below $v=u+\eta$ lies in some cone from a minimal physically feasible missing prefix $z$. Its angular simplex has measure at most $(\eta/v)^2$, since $w(z)\ge uR$. Literal disjoint parent charges of those prefixes, each at least $(w(z)/C)(H-w(z)+C)$, yield, using $K$ for the first bound of (2) and $\kappa$ for the second,
$$
\theta\,\nu(r<u+\eta)\le \frac{\kappa K^3}{24t}
 \frac{\eta^2}{u(u-\eta+\kappa t)(u+\eta)^2}.
$$
This is the same actual angular upper bound as before, derived by $\alpha(t-\alpha)\le t^2/4$ for $\alpha=S/R$. The radial exact formula is
$$ t=3\theta\int c(r)(1-r^3)\,d\nu,\quad
 \theta\int(1-r^3)\,d\nu=\theta-1,\quad c(x)=x^3/(1+x+x^2).$$
Since $c'$ is increasing, applying the angular bound at all positive $\eta_j=j/4000$, $1\le j\le120$, gives the same lower Riemann sum as the paid-angular checkpoint, now with $K=4.228$, $\kappa=5/8$. Under $t\le t_1=.07561$, use the established $t\ge t_0=.0698074$ and $u\ge(1-t_1)/2$ in each bound. The exact sum forces $t>.075620$, contradiction.

Consequently when $m\ge20000$ we have
$$ m<\frac{4.228^3}{6(25/18)(.07561)^3},$$
whose floor is 20,982. Smaller multiplicities already meet this conclusion. No finite family of candidate semigroups was searched to obtain it.

## Replay

Save as check_true_tail_moments.js and run with Node.js. It executes the exact 10th-degree polynomial construction, three Bernstein positivity certificates, 1,000 rational pointwise envelope intervals, all aspect corners, and 120 actual angular bounds. The only external input is the published Fu–Xue–Zong tetrahedron covering lower bound $25/18$, via the radial moment bound. The proof has no dependence on unverified sharp-covering literature.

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
 const d=padd(C(one),mon(1,0,Q(-BigInt(j)))),s=Q(BigInt(j+2),BigInt(j+4));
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
const ab=Q(1807n,1000n),bb=Q(101n,100n),em=Q(1n,26n);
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

const th=Q(25n,18n),s0=Q(698074n,10000000n),s1=Q(7561n,100000n);
const KK=Q(4228n,1000n),kk=Q(5n,8n),gC=Q(51n,104n),cap=Q(111n,100n);
ck(500000n*207n**2n>3n*16n**3n*1293n**2n && 49n**3n<120000n,"H/C>13, H/m>46 for m>=20000");
const emax=Q(1n,46n),D=add(div(ab,two),mul(sub(div(ab,two),bb),emax));
ck(gt(sub(mul(ab,sub(div(one,two),mul(Q(3n,2n),emax))),mul(bb,emax)),zero)&&gt(mul(cap,D),one),"ratio optimized at zero first head");
const amax=div(add(div(one,two),cap),gC),both=div(add(one,cap),gC),K3=pow(KK,3);
for(const r of [one,two])for(const s of [one,two,amax]){
 ck(gt(K3,div(pow(add(two,add(r,s)),3),mul(r,s))),"actual ratio maximum on corner");
}
ck(gt(K3,div(pow(add(two,both),3),mul(two,sub(both,two)))),"two large generator ratios");
ck(gt(kk,div(amax,add(two,amax))),"bound C/S");
const u=div(sub(one,s1),two),u2=pow(u,2),u3=pow(u,3),du=add(one,add(u,u2));
const c=div(u3,du),cp=sub(one,div(add(one,mul(two,u)),pow(du,2)));
const base=mul(sub(th,one),c),coef=div(mul(kk,K3),mul(Q(24n),s0));
let total=zero,positive=0;
for(let j=1n;j<=120n;j++){
 const eta=Q(j,4000n),v=add(u,eta);
 const B=div(mul(coef,pow(eta,2)),mul(mul(u,add(sub(u,eta),mul(kk,s0))),pow(v,2)));
 const value=sub(sub(th,one),mul(B,sub(one,u3))),mass=gt(value,zero)?value:zero;
 if(mass[0]>0n)positive++;
 total=add(total,mul(Q(1n,4000n),mass));
}
const lower=mul(Q(3n),add(base,mul(cp,total)));
ck(gt(lower,s1),"120 actual angular charges force t>.07561");
const bound=div(K3,mul(mul(Q(6n),th),pow(s1,3))),floor=bound[0]/bound[1];
console.log("Paid radial lower bound "+(lower[0]*1000000n/lower[1])+"/1e6; positive layers "+positive+"; multiplicity <= "+floor+".");
```
