# Paid angular scarcity for the canonical Apéry tile

**Theorem.** Every negative-W semigroup of embedding dimension four has $m\le30,450$.

The proof refines the [radial moment bound](radial-moment.md). Its only needed inputs are the published covering bound, exact head and missing-word identities, the modular fibre comparison with $207/500$, and its unconditional normalized head bound $t>.0698074$. The improvement is not an extrapolation of the cheapest-hole hinge: it charges the **angular sets** cut out by every actually paid missing prefix, then uses the entire radial profile.

## 1. Sharpen the true long-fibre ratio at multiplicity at least 30,000

Let $A=a_1$, $C=a_3$, $P=\prod_i a_i$, $S=\sum_i a_i$, $H=c+m-1$, $R=H+S$, and $T=m(W+m-1)$. With $\theta=R^3/(6 P m)$, $\theta\ge25/18$, set
$$t=(T/m+S)/R.$$
As in the radial checkpoint, $0\le T\le m(m-2)$, $S/A<1707/207$, so $C/A<1293/207$, and the actual tile $U=D+[0,1)^3$ contains the real positive simplex of unit-normalized radius $(1-t)/2$. Here $D$ is the hereditary canonical Apéry section.

Suppose $m\ge30000$. Then
$$H/C=(R-S)/C\ge (6\theta m)^{1/3}(A/C)^{2/3}-3>15,$$
using $S/C\le3$, $P\ge A^2C$ and the exact cube check at $30000$.

Normalize by $m$ and write $\gamma_i=a_i/m$, $G=\gamma_1$, $H_0=H/m$, $s=T/m^2$, and $h_i$ for the normalized mean head slacks. Let $L_1$ be the true physical normalized length of a 1-fibre, and $\rho_1=\mathbb E L_1/H_0$. The fibre identity gives $s-h_1\le2s\rho_1$, with $\rho_1>0$, under $H_0>4s$.

For any $\gamma_j\ge2G$, use the continuous forward shift of the sampled remainders modulo $\gamma_j$, as before, on an interval of length $L_1+G$. In normalized units for this one modulus write $g=G/\gamma_j\le1/2$, $h=H_0/\gamma_j>15$, and $\ell=L_1/\gamma_j$. For an interval of length $L$ in modulus one, its mean remainder is at least $1/2-1/(8L)$: decompose it into whole periods and a terminal piece of length $\eta$, whose integral is at least $\eta^2/2$, and use $\eta(1-\eta)\le1/4$. The exact short-interval lower bound is $L/2$ when $L\le1$.

After subtracting the shift cost $g/2$, the discrete lower bound for $\ell\le1-g$ is $\ell/2$. For $\ell\ge1-g$ use the concave function
$$f(\ell)=\frac{1-g}{2}-\frac{1}{8(\ell+g)}.$$
At $\ell=1-g$, $f\ge1/8$, while $((1-g)/h)f(h)\le1/(2h)<1/8$. At $\ell=h$ the same line meets $f$. Concavity, and the short-interval estimate below the left endpoint, prove that the true remainder mean is at least $(\ell/h)f(h)$. Restoring units and averaging,
$$h_j\ge\rho_1\left(\left(\frac12-\frac1{8\cdot15}\right)\gamma_j-\frac G2\right)
 =\rho_1\left(\frac{59}{120}\gamma_j-\frac G2\right)\qquad(\gamma_j\ge2G).$$
Thus for the two ratios $r_i=a_i/A$, $i=2,3$,
$$\sum_{r_i\ge2}\left(\frac{59}{120}r_i-\frac12\right)\le2s/G<2.$$
If there is only one large ratio it is at most $300/59$; if both are large, their sum is at most $360/59$. In the first case the maximum of $(2+r_2+r_3)/(r_2r_3)^{1/3}$ on a rectangular envelope is at a corner (each one-variable derivative changes sign at most once, from negative to positive); this also covers both ratios $<2$. In the both-large case the product is at least $2(r_2+r_3-2)$ and the resulting bound increases with the sum. Exact cube checks at these corners and at the sum endpoint give
$$\frac{S+T/m}{P^{1/3}}<K=4.702. \tag{1}$$

## 2. Distinct true parent edges bound each missing angular stratum

Let $\nu$ be normalized area on the physical directions of the positive simplex, and $r(\omega)\in[u,1]$ be the radial extent of $U$ normalized by $R$, where $u=(1-t)/2$. For $\eta>0$, put $v=u+\eta$ and $\beta(v)=\nu\{r<v\}$. We only use $t\le.07427$, $\eta\le.02$ below, so $vR<H$.

If $r(\omega)<v$, the point of radius $vR$ on that ray is missing from the continuous unit-cube tile. Some minimal missing discrete prefix $z$ is dominated by its coordinate floor, hence by the point. For this fixed prefix the corresponding angular simplex has fraction
$$\left(1-\frac{w(z)}{vR}\right)^2\le(\eta/v)^2,$$
because the averaged first-failure lemma gives $w(z)\ge uR$. Every such minimal prefix has exact parent-edge cost
$$C(z)=|z|H-(|z|-1)w(z)
 \ge \frac{w(z)}{C}(H-w(z)+C)
 \ge \frac{uR}{C}(H-vR+C).$$
These charges are disjoint across distinct missing children. With $\alpha=S/R$, $c_*=C/R$ and $\kappa=1293/1707$, $c_*\le\kappa\alpha$ and $T=mR(t-\alpha)$. Thus the angular union bound gives
$$\begin{aligned}
\beta(v)&\le m\frac{(t-\alpha)c_*}{u(1-\alpha-v+c_*)}\frac{\eta^2}{v^2}\\
&\le m\frac{\kappa\,t^2}{4u(u-\eta+\kappa t)}\frac{\eta^2}{(u+\eta)^2}.
\end{aligned}$$
For the second line use monotonicity of $c_*/(1-\alpha-v+c_*)$, $\alpha(t-\alpha)\le t^2/4$, $\alpha\le t$, and $1-t=2u$. Using (1) and the exact covering-volume equation $m\theta\le K^3/(6t^3)$, we obtain
$$
\theta\beta(u+\eta)\le
 \frac{\kappa K^3}{24t}\frac{\eta^2}{u(u-\eta+\kappa t)(u+\eta)^2}.
\tag{2}$$
This bound uses real missing cones and actual counted charges. It does not require the cones to be disjoint, nor does it assume that different angular strata are independently occupied.

## 3. Sum the paid angular layers

Write $c(x)=x^3/(1+x+x^2)$. The radial moment identity and the chord bound can be expressed exactly as
$$t=3\theta\int c(r)(1-r^3)\,d\nu,\qquad \theta\int(1-r^3)\,d\nu=\theta-1.$$
Assume for contradiction $t\le t_1=.07427$, and let $t_0=.0698074$, $u_*=(1-t_1)/2$. The previous unconditional radial bound gives $t\ge t_0$. Then $c(r)-c(u)\ge c'(u_*)\sum_{\eta_j\le r-u}(\eta_j-\eta_{j-1})$ for any increasing grid, since $c''(x)=6x(1+x)/(1+x+x^2)^3\ge0$. Take $\eta_j=j/4000$ for $j=0,\ldots,80$.

For each layer, $\theta\int_{\{r\ge u+\eta_j\}}(1-r^3)\,d\nu\ge(\theta-1)-(1-u^3)\theta\beta(u+\eta_j)$. Bound this below by its nonnegative part after substituting $\theta\ge25/18$, $u\ge u_*$ and $t\ge t_0$ into (2). Consequently
$$
t\ge 3(25/18-1)c(u_*)+
 3c'(u_*)\sum_{j=1}^{80}(\eta_j-\eta_{j-1})
 \left[25/18-1-(1-u_*^3)\,
 \frac{\kappa K^3}{24t_0}
 \frac{\eta_j^2}{u_*(u_*-\eta_j+\kappa t_0)(u_*+\eta_j)^2}\right]_+.
$$
The exact rational sum exceeds $.074286$, thus exceeds $t_1$. This contradicts $t\le t_1$. Finally $m<K^3/[6(25/18)t_1^3]$, whose floor is 30,450. If $m<30000$ the conclusion already holds, completing the proof.

Save as check_paid_angular.js and run with Node.js. The integer/rational checks are exhaustive over the 80 layer bounds, not over candidate semigroups. The reference for the covering density used is Fu–Xue–Zong, [Lower Bounds on Lattice Covering Densities of Simplices](https://epubs.siam.org/doi/10.1137/22M1514155).

```js
"use strict";
const ck=(ok,s)=>{if(!ok)throw Error(s);};
function gcd(a,b){if(a<0n)a=-a;while(b){const t=a%b;a=b;b=t;}return a;}
function Q(a,b=1n){if(b<0n){a=-a;b=-b;}const g=gcd(a,b);return [a/g,b/g];}
const add=(a,b)=>Q(a[0]*b[1]+a[1]*b[0],a[1]*b[1]);
const neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b));
const mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]);
const pow=(a,k)=>Q(a[0]**BigInt(k),a[1]**BigInt(k));
const gt=(a,b)=>a[0]*b[1]>a[1]*b[0],P=(a,b)=>gt(a,b)?a:b;
const one=Q(1n),two=Q(2n),three=Q(3n),zero=Q(0n);
const A=Q(1293n,1707n),K=Q(4702n,1000n),th=Q(25n,18n),t0=Q(698074n,10000000n),t1=Q(7427n,100000n);
ck(250000n*207n**2n>18n**3n*1293n**2n,"H/a_max > 15 for m >= 30000");
const alpha=Q(59n,120n),M=div(Q(5n,2n),alpha),M2=div(three,alpha),K3=pow(K,3);
for(const r of [one,two])for(const s of [one,two,M]){
 ck(gt(K3,div(pow(add(two,add(r,s)),3),mul(r,s))),"aspect bound at literal corner");
}
ck(gt(K3,div(pow(add(two,M2),3),mul(two,sub(M2,two)))),"two large axes");
const u=div(sub(one,t1),two),u2=pow(u,2),u3=pow(u,3),du=add(one,add(u,u2));
const c=div(u3,du),cp=sub(one,div(add(one,mul(two,u)),pow(du,2)));
const base=mul(sub(th,one),c),coef=div(mul(A,K3),mul(Q(24n),t0));
let total=zero,positive=0;
for(let j=1n;j<=80n;j++){
 const eta=Q(j,4000n),v=add(u,eta);
 const B=div(mul(coef,pow(eta,2)),mul(mul(u,add(sub(u,eta),mul(A,t0))),pow(v,2)));
 const mass=P(zero,sub(sub(th,one),mul(B,sub(one,u3))));
 if(mass[0]>0n)positive++;
 total=add(total,mul(Q(1n,4000n),mass));
}
const lower=mul(three,add(base,mul(cp,total)));
ck(gt(lower,t1),"paid angular strata contradict t <= .07427");
const bound=div(K3,mul(mul(Q(6n),th),pow(t1,3))),floor=bound[0]/bound[1];
ck(floor===30450n&&floor>=30000n,"exact final multiplicity bound");
console.log("Paid radial lower bound "+(lower[0]*1000000n/lower[1])+"/1e6; positive strata "+positive+"; multiplicity <= "+floor+".");
```
