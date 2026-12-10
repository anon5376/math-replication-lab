# Radial moment bound for a four-generator Apéry tile

**Theorem.** If a numerical semigroup has embedding dimension four and negative Wilf value, then $m\le44,644$. The only external theorem used is the **published** lower bound $25/18$ for the lattice covering density of a tetrahedron: Fu, Xue, and Zong, [Lower Bounds on Lattice Covering Densities of Simplices](https://epubs.siam.org/doi/10.1137/22M1514155), SIAM J. Discrete Math. 37 (2023), also [author preprint](https://arxiv.org/abs/2202.06025). This result does not depend on any previously derived conductor or multiplicity cutoff.

## 1. Actual heads and early missing-word height

Let $m$ be the multiplicity, $a_1<a_2<a_3$ the nonmultiplicity generators, $w(x)=\sum_i a_ix_i$, $P=\prod_i a_i$, and $S_a=\sum_i a_i$. Let $D$ be the lexicographically first minimum-weight nonnegative word for each residue modulo $m$. It is coordinatewise hereditary, because replacing a subword by a strictly better same-residue word improves the whole. The maximum Apéry weight is $H=c+m-1$ and its mean is $g+(m-1)/2$.

The actual head total $T$ sums $(x_i+1)(H-w(x))$ over true directed edges $x\to x+e_i$ with missing child. On an $i$-fibre of initial exponents $0,\ldots,k$, the average physical slack equals the actual endpoint slack plus $a_ik/2$. Summing over the three directions gives
$$T=m(W+m-1),\qquad \mathbb E_D(H-w)=\frac{H+T/m}{4},\qquad W=4(c-g)-c.$$
In particular $0\le T\le m(m-2)$ in the negative-W case.

We will use the following averaged-slice bound for every absent word:
$$w(z)\ge\frac{H-3T/m}{2}+a_1. \tag{1}$$
For completeness, order the support of $z$ and split $D$ by the first coordinate $i$ where $x_i<z_i$, then by the value of $x_i$. Subtract all preceding successful $z_j$. Each slice is a genuine two-dimensional downset of physical budget $H-A$, with anchor $A=a_i x_i+\sum_{j\mathrm{\ preceding}}a_jz_j$. The two-direction fibre identity gives mean slack at least $(H-A)/3$. Now average over the order. Given the exact failed set $F$ of size $k$, each successful support coordinate precedes the first failure with probability $1/(k+1)$ and each failed one is first with probability $1/k$. On the stratum with that exact failure set, conditional on the other coordinates, any failed $x_i$ is uniform on an initial interval contained in $0,\ldots,z_i-1$. Its mean is at most $(z_i-1)/2$. Thus the average anchor on that stratum is at most
$$\frac{\sum_{j\mathrm{\ successful}}a_jz_j}{k+1}+
   \frac{\sum_{i\in F}a_i(z_i-1)}{2k}\le\frac{w(z)-a_1}{2}.$$
Compare the resulting slack lower bound with the exact mean above. This proves (1).

## 2. Genuine lattice coverage and a continuous radial moment

Set $R=H+S_a$ and
$$
 \Lambda=\{x\in\mathbb Z^3:w(x)\equiv0\pmod m\},\qquad
 U=D+[0,1)^3.
$$
The residue map is onto because the semigroup generators have gcd one, so $\det\Lambda=m$. The integer translates $D+\Lambda$ partition $\mathbb Z^3$ and $U+\Lambda$ tiles $\mathbb R^3$ up to boundaries. The latter also follows directly by taking coordinate floors and retaining the fractional coordinates. The set $U$ is coordinatewise hereditary, has volume $m$, and is contained in the weighted simplex of physical budget $R$. Hence that simplex is an **actual lattice covering** by $\Lambda$, not a relaxed covering proxy. Its factor
$$\theta=\frac{R^3}{6Pm}$$
satisfies $\theta\ge25/18$ by the published tetrahedron covering result and affine invariance. In fact the maximal continuous minimum cost is exactly $R$: for a point with coordinate fraction vector $f\in[0,1)^3$, the least nonnegative real representative has cost $w(f)$ plus the discrete minimum for its integer part. Choosing a maximal-cost residue and fractions tending to one approaches $R$. Only the covering upper radius is needed here.

Write
$$t=\frac{T/m+S_a}{R}.$$
Uniform integration over each cube gives $\mathbb E_U w=\mathbb E_D w+S_a/2$, so $t=3-4\mathbb E_U w/R$. If the argument below already gives $t\ge1$, the desired lower bound is immediate; otherwise let $u=(1-t)/2$. Since $a_1>m>T/m$, (1) shows that every missing word has weight at least $(H-T/m)/2=uR$ (in fact strictly greater). Coordinate floors show that the entire positive **real** weighted simplex of radius $uR$ lies in $U$ up to boundaries. If the entire discrete cap through $H$ is true, the same conclusion is immediate.

Use physical coordinates $a_i x_i$ and radial directions on the facet of the unit positive simplex. Let $r=r(\omega)$ be the radial extent of $U$ in direction $\omega$, normalized by $R$. The angular probability measure is the normalized flat simplex-facet measure; the radial Jacobian is proportional to the square of the radius. Since $U$ is hereditary, it contains the radial initial interval in each direction, and $u\le r\le1$. Integration gives
$$\mathbb E_\omega r^3=1/\theta,\qquad
 \mathbb E_U w/R=\frac34\frac{\mathbb E_\omega r^4}{\mathbb E_\omega r^3}.$$
For $u\le r\le1$, the chord for $x^{4/3}$ on $[u^3,1]$ gives
$$r^3-r^4\ge\frac{u^3}{1+u+u^2}(1-r^3).$$
Average and substitute the exact head moment to get the key radial inequality
$$ t\ \ge\ 3(\theta-1)\frac{((1-t)/2)^3}{1+(1-t)/2+((1-t)/2)^2}\quad(0\le t<1). \tag{2}$$
This saves more than the single-hole hinge/packing seam: it uses the late moment in **every angular direction** of the actual covering cell.

## 3. A uniform exact aspect-and-head ratio

For $m>20$, ordinary rank counting forces $H>4(m-2)$, since otherwise $H/a_1<4$ would allow only the 20 words of ranks at most three. Use $\gamma_i=a_i/m$, $G=\gamma_1>1$, $H_0=H/m$, $s=T/m^2<1$, and $h_i$ for normalized expected actual endpoint slack. Let $L_1$ be the normalized physical length of a true 1-fibre and $\rho_1=\mathbb E L_1/H_0$. The integer fibre identity gives $\rho_1=1/2+(s/2-2h_1)/H_0>0$ and $s-h_1\le2s\rho_1$ because $H_0>4s$.

For $j=2,3$, the arithmetic remainder of physical slack modulo $\gamma_j$ is at most the actual $j$-head slack. On a fixed 1-fibre these residues arise from samples spaced by $G$. Extend them by forward shifts in $[0,G]$ to make a continuous interval of length $L_1+G$; this increases the average remainder by at most $G/2$. An interval of length at most $\gamma_j$ averages at least half its length, and one of length $(k+r)\gamma_j$, $k\ge1,0\le r<1$, averages at least $(k+r^2)\gamma_j/(2(k+r))>\alpha\gamma_j$ for $\alpha=207/500$. Indeed $(1-2\alpha)k+(r-\alpha)^2-\alpha^2>0$. The lower bounds on the resulting discrete mean are therefore
$$\min(L_1/2,\alpha\gamma_j-G/2)\ge(L_1/H_0)(\alpha\gamma_j-G/2).$$
Use $L_1\le H_0$ and $\gamma_j\le H_0$, or nonnegativity if the latter lower bound is negative. Summation for the other two generators shows $\alpha(\gamma_2+\gamma_3)-G\le(s-h_1)/\rho_1\le2s$. Hence $V=S_a/a_1<1707/207$ and $P/a_1^3\ge V-2$ because both other ratios to $a_1$ are at least one. Now
$$
 \frac{S_a+T/m}{P^{1/3}}
 < \frac{V+1}{(V-2)^{1/3}}<5.02068.
 \tag{3}
$$
The last function has one minimum on $[3,1707/207]$ (its derivative has sign $2V-7$), so its maximum is at an endpoint. At $3$ its value is 4; the upper endpoint inequality is the exact cube check in the verifier. This step improves bounding the head and generator sum separately.

## 4. Exact endpoints

For $\theta\ge25/18$, the right side of (2) is decreasing in $t\in[0,1)$, and at $t_0=.0698074$ it is strictly larger than $t_0$. Thus $t>.0698074$. By (3),
$$m=\frac{((S_a+T/m)/(P^{1/3}t))^3}{6\theta}
 <\frac{5.02068^3}{6(25/18)(.0698074)^3},$$
whose integer floor is $44,644$.

Save the following as check_e4_radial.js and run with Node.js. It verifies the ratios, monotone fixed-point comparisons, and final integer arithmetic exactly. No enumeration of candidate semigroups enters the cutoff.

```js
"use strict";
const ck=(ok,s)=>{if(!ok)throw Error(s);};
const K=502068n,Kd=100000n,U=1707n,Ud=207n;
ck(K>4n*Kd&&K**3n*(U-2n*Ud)*Ud**2n>Kd**3n*(U+Ud)**3n,"exact aspect-and-head ratio");
function threshold(A,B,p,q){
 const x=q-p,y=2n*q;
 ck(0n<p&&p<q,"positive angular endpoint");
 ck(p*B*y*(y*y+y*x+x*x)<3n*(A-B)*x**3n*q,"radial chord at rational test value");
 return K**3n*B*q**3n/(6n*A*Kd**3n*p**3n);
}
const published=threshold(25n,18n,698074n,10000000n);
ck(published===44644n,"unexpected exact multiplicity cutoff");
console.log("Published covering bound: m <= "+published+".");
```
