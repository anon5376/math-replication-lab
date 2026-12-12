# A signed-winner radial bound for five generators: m at most 807,045,116

**Strongest limits.** The companion [missing-section proof](missing-sections.md) improves the cutoff to 2,694,435 and the [terminal-axis proof](terminal-axis.md) bounds the conductor by 18,706 times the multiplicity. The older signed-angle argument below remains useful as an independent proof and for the physical moment bound.

**Theorem.** Any numerical semigroup of embedding dimension five that violates Wilf has multiplicity at most **807,045,116**. The argument uses the published four-dimensional simplex covering bound and exact identities on canonical Apéry representatives. It does not settle the remaining multiplicities.

## 1. Exact negative head charge and a full low cap

Let m be the multiplicity, a_1<...<a_4 the other generators, A=a_1, C=a_4, S=sum a_i, P=product a_i, and w(x)=sum a_i x_i. The canonical Apéry section D chooses the lexicographically first lightest nonnegative word for each residue modulo m. Improving a subword improves the whole word (lex order is translation invariant), so D is hereditary, m has exactly one representative per residue, and H=max_D w=c+m−1. The average wbar=g+(m−1)/2. On an i-fibre, its endpoint slack δ_i=H−w(endpoint) is repeated at every word in the fibre. Its mean physical slack is its endpoint slack plus half the physical fibre length. Summing these four identities gives

    tau=(1/m) sum_{x,i} δ_i(x)
       =4H−5 wbar = W_5+3(m−1)/2.
    E(H−w)=(H+tau)/5.                                       (1)

Here W_5=5(c−g)−c. Negativity implies 0≤tau<1.5m<1.5A.

For any absent z, order its positive coordinates arbitrarily. Partition D by the first failed coordinate i, meaning x_i<z_i, and by its value. Shift successful earlier coordinates j down by z_j. Each part becomes a 3-dimensional true downset with physical cap H−B, where B=a_i x_i+sum_{j before i} a_j z_j. The 3-dimensional fibre identity makes its mean slack at least (H−B)/4. Now average over all support orders. For a word with exact failure set F of size f≥1, each failed coordinate is chosen first with probability 1/f, while each successful coordinate precedes all failures with probability 1/(f+1). Conditional on F and fixed coordinates other than i∈F, the allowed x_i form an initial interval in [0,z_i−1]; so E(x_i|F)≤(z_i−1)/2. It follows stratum by stratum that

    E(B|F)≤ sum_{j not in F} a_j z_j/(f+1)
             + sum_{i in F} a_i(z_i−1)/(2f)
           ≤ [w(z)−A]/2.

The sum over j here only includes the support of z. Combine with (1) to get, for every absent z,

    w(z) ≥ A+(2/5)(H−4 tau).                               (2)

Set R=H+S and t=(tau+1.5 S)/R. The right side of (2) is at least (2/5)(1−t)R, since A+S/5≥1.8A>1.2 tau. Thus every word of weight below (2/5)(1−t)R is present.

## 2. Exact simplex cover and the angular gain from true winners

The lattice L={z∈Z^4:w(z)≡0 mod m} has covolume m. The tile D+[0,1)^4 is a fundamental domain of L; for any real point, use the residue of its floor and the fractional part. It is contained in the simplex of radius R measured by w, so that simplex plus L covers R^4. By Fu, Xue and Zong, [Lower Bounds on Lattice Covering Densities of Simplices, SIAM J. Discrete Math. 37 (2023)](https://epubs.siam.org/doi/10.1137/22M1514155), [preprint](https://arxiv.org/abs/2202.06025),

    theta = R^4/(24 P m) ≥ theta0=343/264.                    (3)

After scaling coordinates by a_i, take angular directions uniformly on the standard simplex sum p_i=1. The tile is downward closed, so its normalized terminal radius r(p) lies in [u,1] whenever u≤(2/5)(1−t). By radial integration, E r^4=1/theta. The mean physical weight on the genuine tile is wbar+S/2, and radial integration also gives
    (wbar+S/2)/R = (4/5) E r^5/E r^4.
Thus t=4 theta E[r^4(1−r)]. With b(r)=r^4/(1+r+r^2+r^3),

    t = 4 theta E[(1−r^4)b(r)] ≥ 4(theta−1)b(u).            (4)

The explicit base check u=(2/5)(1−.01774) makes the final RHS exceed .01774, so t>.01774. For the stronger threshold use the following angular statement, with no aspect bound on a_i until Section 3.

For a minimal absent z (all proper subwords present), its actual canonical winner y of the same residue has disjoint support: otherwise deleting a common unit would contradict the canonical predecessor of z. In particular a full-support minimum absent word has y=0, and there is at most one, since the signed parts of the difference of two such words would be distinct true proper subwords of the same residue. This uses the same hereditary split as Friedrichs' [canonical staircase](https://github.com/LckyLke/wilf-four/blob/0566191b81ccbfe851b21a0706d9224ff54cf76f/Wilf/Stair.lean), not its rank-three geometry.

Given distinct minimal absent z,z' of weight ≤vR and winners y,y', put g=z meet z' coordinatewise and q=y−y'. If

    w(g) > (v−u)R + max(w(q_+),w(q_-)),

subtract the oriented lattice relations z−y and z'−y'. The difference is nonzero because each relation's positive part recovers its absent word. Its two signed parts are distinct equal-residue words of weights at most w(z)−w(g)+w(q_-) and w(z')−w(g)+w(q_+). The displayed inequality puts both in the full true low cap, impossible. In particular for support of size three, fix a missing support, its complementary axis, and a choice of dominant index j such that a_j z_j≥w(z)/3. Then w(g)≥uR/3. On the complementary axis, the winner weights are in [0,vR] and any two are spaced by at least [u/3−(v−u)]R. Consequently the number of support-three minimal absent words of weight ≤vR is at most

    N_3(v)=12[1+floor(v/(u/3−(v−u)))]                       (5)

when the denominator is positive. Unlike pricing all possible lower projections by their maximum size, this cap does not grow with m.

If r(p)<v, then the floor at weighted radius vR dominates at least one minimal absent z, of weight between uR and vR. For a fixed z this domination in angular coordinates specifies p_i≥a_i z_i/(vR); its uniform angular measure is at most eps^3, eps=1−u/v. All support-one and support-two missing words together can only occur when the two largest angular coordinates have sum ≥1−eps. For eps≤1/3 the latter event has probability exactly 18 eps^2−30 eps^3: choose its two smallest coordinates x,y in six ways, require x+y≤eps, and integrate uniform density 6 over the remaining coordinate interval of length 1−x−y−2 max(x,y). The three integrals over x,y are eps^2/2, eps^3/3 and eps^3/4 respectively. Thus

    Pr(r<v) ≤ B(v)=18 eps^2+(N_3(v)−29) eps^3.              (6)

The one possible full-support obstruction contributes the extra +eps^3 in (6). This is a union bound; duplicate witnesses and ties cause no problem.

Use b'(u)>0 and convexity: b(x)=x−1+1/(1+x+x^2+x^3), and the numerator of b'' is 12x^2+16x^3+12x^4. Thus (4) strengthens to

    t ≥ 4[(theta0−1)b(u)
           + b'(u) integral_{v=u}^1 {theta E[(1−r^4)1_{r≥v}]} dv].
                                                               (7)

For each v in (6), the integrand is at least max(0,theta0−1−theta0 B(v)(1−u^4)). In fact it is nonnegative and at least theta−1−theta B(v)(1−u^4); whenever the written bound is positive, this latter expression increases in theta. At u=(2/5)(1−.0221), take the 250 consecutive right endpoints v=u+j/5000. The actual layer mass is nonincreasing, so each right-endpoint bound is a valid lower rectangle. All denominator and eps hypotheses hold. Exact rational replay below gives 223 positive rectangles and (7) greater than .022146003. This contradicts t≤.0221. We have proved the uniform physical gap

    t > .0221.                                               (8)

## 3. A genuine finite aspect bound

Normalize physical quantities by m, writing gamma_i=a_i/m, G=A/m, H0=H/m, s=tau/m≤1.5, h_i=E delta_i/m. Let L be the normalized physical length of the first-axis fibre containing a random word, and rho=E L/H0. Since m>330 forces H0>7.5 (otherwise every word has degree ≤7 and there are at most binom(11,4)=330), the fibre identity gives

    rho=2/5+(2s/5−2h_1)/H0 >0,
    (s−h_1)/rho ≤ (5/2)s.                                  (9)

For the second inequality, (5/2)s rho−(s−h_1)=[s^2+h_1(H0−5s)]/H0≥0.

For each j>1, physical slack modulo gamma_j is bounded above by the actual normalized j-head slack. Along a coordinate-1 fibre, append a continuous uniform forward shift in [0,G] to each equally spaced slack (ordered increasingly). This builds a continuous interval of length L+G. The shift raises mean remainder by at most G/2. For an interval of length x≤gamma_j, mean remainder is at least x/2. For interval length (n+r)gamma_j, n≥1 and 0≤r<1, it is at least (n+r^2)gamma_j/[2(n+r)]>(207/500)gamma_j; the latter follows by completing the square in r. Thus mean true j-head slack along the first fibre is at least min(L/2,(207/500)gamma_j−G/2), which is at least (L/H0)((207/500)gamma_j−G/2) (use nonnegativity if the last factor is negative, and gamma_j≤H0 from its Apéry generator). Summing and using (9) yields

    U=S/A < 1+(1.5+3.75)/(207/500)=2832/207=:U0.              (10)

This basic argument alone gives a cutoff 7,129,714,849 with (4) and P/A^4≥U−3. The subsequent proof improves it substantially.

For m≥10^7, rank counting gives H/A≥(24m)^(1/4)−4>100. Also C/A≤U0−3 and P≥C A^3; (3) implies R/C≥(24m)^(1/4)/(U0−3)^(3/4)>17, hence H/C>13 since S/C≤4. These inequalities are checked in exact integers below. The range m<10^7 is already below the sought cutoff.

For the remaining aspect estimate, write ε=A/H, X=ε x_1, Z=ε b_1 where b_1 is the true first-fibre endpoint exponent. For each integer p let F_p(z)=product_{j<p}(z−j ε), and D(x)=(sum_{j>1}δ_j−4δ_1)/H. The exact factorial-tail recurrence is

    E F_{p+1}(Z) = [(p+2)/(p+5)]
       [(1−p ε) E F_p(Z)+(p+1) E(F_p(X)D(x))].               (11)

For proof, translate the tail x_1≥q by −q e_1. All repeated endpoint slacks are unchanged for retained words. Apply (1) before dividing by the number of words and expand its mean slack using coordinate 1. With I=1_{x_1≥q}, this is (5/2)E[(Z−qε)I]=(1−qε)E I+E(D I). For p≥1 multiply by binom(q−1,p−1) and sum q≥p. The two exact sums at integer x_1 are binom(x_1,p) and p binom(x_1+1,p+1). Conditional on the fibre endpoint b_1=b, their means are binom(b,p)/(p+1) and p(b+2)binom(b,p)/[(p+1)(p+2)]. Substitution immediately gives (11) after using ZF_p(Z)=F_{p+1}(Z)+p εF_p(Z). For p=0, the same identity follows directly from q=0. In particular E Z=rho.

For j with gamma_j≥2G one has ε≤1/26. Let p_*(z)=z/10+(9/10)(1−(1−z)^10). The exact polynomial verifier below expands p_* in falling factorials, substitutes (11), and certifies on 0≤ε≤1/26, 0≤X≤1:

    E p_*(Z)=a(ε) rho+E[b(ε,X) D(x)],
    a(ε)≥2.15,       −1.01≤b(ε,X)≤0.                        (12)

The use of b here is a polynomial in different arguments than the scalar radial function in (4). For completeness, the recurrence constructs coefficient polynomials A_1=1, B_1=0 and
 A_{p+1}=((p+2)/(p+5))(1−pε) A_p,
 B_{p+1}=((p+2)/(p+5))[(1−pε) B_p+(p+1)F_p(X)].
Convert ordinary powers by the Stirling identity z^i=sum_j S(i,j) ε^(i−j) F_j(z), then use exact Bernstein coefficients of a−2.15, b+1.01 and −b/X (which is polynomial). The verifier checks every coefficient on finite dyadic subdivisions. It therefore establishes the inequalities on the whole two-variable box, not a grid interpolation.

The fibre remainder estimate can now use all moments. For gamma_j≥2G, writing r=L/H0 and C_j=gamma_j, the same shifted-interval argument gives a mean j-remainder on this first fibre of at least

    ((51/104) C_j−G/2) p_*(r).                               (13)

If L+G≤C_j, the lower L/2 suffices using p_*≤9.1r and H0/C_j≥13. Otherwise set l=(L+G)/C_j≥max(1,13r) and F=.5−G/(2C_j)≥.25. The interval remainder lower bound is C_j(F−1/(8l)), by n+r^2=n+r−r(1−r). Inequality (13) follows from l[1+25(1−p_*(r))]≥13. Indeed write 1−p_*=(1−r) f(r), f=.1+.9(1−r)^9. The exact finite intervals in the script prove max(1,13r)f(r)≥13/25 by endpoint monotonicity. For r≤1/13 this gives 25(1−r)f≥12; for r≥1/13 it gives 25rf≥1, and both imply the claim.

Combining (12) with true slack nonnegativity gives E p_*(Z)≥2.15 rho−1.01(s−h_1)/H0. This lower bound is positive even at h_1=s by (9) and H0>100. For fixed s and H0 the ratio (s−h_1) divided by this affine lower bound decreases in h_1 (its derivative has numerator minus the denominator at h_1=s). With h_1=0 its maximum is at most

    1.5/[.86−.15*1.5/100] < 7/4.

After division by G>1, sum (13) over j such that r_j=a_j/A≥2:

    sum_{r_j≥2} ((51/104)r_j−1/2) < 7/4.                    (14)

Let k be the number of such axes, with sum ℓ. Then 2k≤ℓ≤(7/4+k/2)/(51/104). Their product is at least 2^(k−1)[ℓ−2(k−1)] for k>0 by repeatedly merging two surpluses above 2. Each other ratio lies in [1,2]. For fixed remaining knobs the function (x+b)^4/x has no interior maximum on a positive interval, since its derivative changes sign only from negative to positive. Thus the upper bound on (tau+1.5S)^4/P is maximized at corners of the small-ratio box. For fixed such corner the same derivative argument applies in ℓ to the quotient with linear denominator ℓ−2(k−1). The all-light k=0 case is handled at its corners, with no heavy denominator. The exact corner check gives

    (tau+1.5 S)^4/P < 6003.                                  (15)

The greatest evaluated corner has k=1, ℓ=78/17, the other ratios 1, and ratio about 6002.54041084. This is a bound on physical Apéry representative profiles, not on a formal simplex with freely chosen axes.

## 4. Combine and replay

From (3), (8), and (15),

    m = (tau+1.5S)^4 / (24 P theta t^4)
      < 6003/[24 (343/264) (.0221)^4].

The floor of the right hand side is 807,045,116. The argument for m≥10^7 plus the trivial inclusion of all smaller m proves the theorem. The finite deterministic checker below verifies all numerical comparisons exactly with BigInt rationals. Additional genuine-semigroup controls in the separate proper-subgroup and signed-winner checkpoint replayed the recurrence at 80 actual (semigroup, exponent) pairs and 586 actual signed missing-word relations. The universal result does not depend on those controls.

Save as check_e5_signed_winner_radial.js and run with Node.js. The certificate prints the basic cutoff, the stronger cutoff, and the positive angular strata; any unjustified Bernstein box or constant throws. The four-simplex covering theorem and the three-dimensional staircase analogy have only the roles stated above.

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

const T0=Q(887n,50000n),T1=Q(221n,10000n),th=Q(343n,264n),kap=Q(6003n);
const three=Q(3n),four=Q(4n),thetaMinus=sub(th,one),r15=Q(3n,2n);
const alpha=Q(207n,500n),U0=Q(2832n,207n),C0=sub(U0,three);
const capSimple=div(pow(mul(r15,add(U0,one)),4),C0);
const t0u=mul(Q(2n,5n),sub(one,T0));
function cut(u){return div(pow(u,4),add(add(one,u),add(pow(u,2),pow(u,3))));}
ck(gt(mul(mul(four,thetaMinus),cut(t0u)),T0),"base radial threshold");
ck(gt(capSimple,pow(mul(r15,Q(5n)),4)),"maximum at the U0 endpoint");
ck(div(capSimple,mul(mul(Q(24n),th),pow(T0,4)))[0]/div(capSimple,mul(mul(Q(24n),th),pow(T0,4)))[1]===7129714849n,"basic cutoff");
const m0=10000000n;
ck(gt(Q(24n*m0),mul(Q(17n**4n),pow(C0,3))),"R/C>17, H/C>13");
ck(24n*m0>104n**4n,"H/A, H/m >100 by rank count");
const budget=Q(7n,4n),hard=Q(51n,104n),Rho=Q(2n,5n),sBound=Q(3n,2n),Hinv=Q(1n,100n);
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
const u=mul(Q(2n,5n),sub(one,T1)),u4=pow(u,4);
const den=add(add(one,u),add(pow(u,2),pow(u,3)));
const cp=sub(one,div(add(add(one,mul(two,u)),mul(three,pow(u,2))),pow(den,2)));
ck(gt(cp,zero),"positive derivative");
let integral=zero,positive=0;const h=Q(1n,5000n),jmax=250n;
for(let j=1n;j<=jmax;j++){
 const delta=mul(h,Q(j)),v=add(u,delta),eps=div(delta,v),gap=sub(div(u,three),delta);
 ck(gt(gap,zero)&&gt(Q(1n,3n),eps),"positive spacing, exact pair-angle domain");
 const ratio=div(v,gap),N3=12n*(ratio[0]/ratio[1]+1n),eps3=pow(eps,3);
 const B=add(mul(Q(18n),pow(eps,2)),mul(Q(N3-29n),eps3));
 const loss=mul(B,sub(one,u4)),L=sub(thetaMinus,mul(th,loss));
 if(gt(L,zero)){ck(gt(one,loss),"positive layer can use theta>=theta0");integral=add(integral,mul(h,L));positive++;}
}
const loss=mul(four,add(mul(thetaMinus,cut(u)),mul(cp,integral)));
const maxm=div(kap,mul(mul(Q(24n),th),pow(T1,4))),bound=maxm[0]/maxm[1];
ck(gt(loss,T1),"winner-spacing radial threshold");
ck(bound===807045116n,"sharp explicit integer threshold from rounded constants");
console.log(JSON.stringify({basicBound:7129714849,bound:Number(bound),KQwhere,K4:Number(KQ[0]*1_000_000n/KQ[1])/1e6,positive,radialLower:Number(loss[0]*1_000_000_000n/loss[1])/1e9}));

```

Optional independent arithmetic and true-semigroup recurrence controls:
`python3 -I -B check_independent_arithmetic.py`.

The [linear conductor reduction](linear-conductor.md) supplies a complementary bound on height for the remaining multiplicities.
