# An explicit finite reduction at fixed embedding dimension

**Theorem.** Let $`S`$ be a numerical semigroup with multiplicity $`m`$, conductor $`c`$, genus $`g`$, and embedding dimension $`e=d+1`$, where $`d\ge2`$. Write $`C=c+m-1`$ and $`W=e(c-g)-c`$. Define

```math
\begin{aligned}
 A_d&=20(d+1)(d-1)10^d,\\
 B_d&=512d(d-1)(d+1)(4/3)^d,\\
 D_d&=2048d^2(d-1)\left[\binom{65d-1}{d}-1\right].
\end{aligned}
```

If $`C/m\ge \max(A_d,B_d,D_d)`$, then $`W\ge0`$. Consequently, for each specified embedding dimension, there is an explicit finite set containing all possible counterexamples. The bound is large and this proof does not check the remaining finite sets. **The general Wilf conjecture remains open.**

The same estimates give a strict gap above $`1/e`$ in the limit inferior of $`(c-g)/c`$ as $`m\to\infty`$ at fixed $`e\ge3`$. This addresses the equality part of [Zhai's Question 1](https://arxiv.org/abs/1111.2779), not the value of the limit. Zhai's theorem gives an all-but-finitely-many bound of $`1/e-\epsilon`$; the argument here works with the endpoint error in the Apéry-weight proof.

## 1. Endpoint defects in Apéry representatives

The cases $`e=1,2`$ are standard: the first is $`\mathbb N`$ and the second has $`c=2g`$ by the two-generator Frobenius and genus formulas. When $`m\le e`$, counting multiples of $`m`$ below $`c`$ gives $`e(c-g)\ge e\lceil c/m\rceil\ge c`$. Assume henceforth $`m>e`$.

Write $`g_1,\ldots,g_d`$ for the other minimal generators, and put $`w(x)=\sum_i g_ix_i`$. The Apéry set consists of the least member of $`S`$ in each residue class modulo $`m`$. Its largest weight is $`C`$: the largest gap is $`c-1`$, and the last gap in each nonzero residue class is its Apéry representative minus $`m`$. Take the lexicographically least nonnegative generator vector for each of the $`m`$ Apéry values; no such representation uses $`m`$. The resulting set $`D`$ is downward closed coordinatewise. Indeed, subtracting a generator subvector preserves Apéry membership (otherwise an Apéry value minus $`m`$ would be in $`S`$); a lexicographically smaller representation of that subvector's value would extend to a smaller representation of the original value. The set $`D`$ contains zero and every unit vector by minimality, and its weights are injective modulo $`m`$.

For $`x\in D`$ let $`r_i(x)`$ be $`C`$ minus the weight of the endpoint obtained by increasing the $`i`$-th coordinate as far as $`D`$ allows. Put $`R=\sum_{x\in D}\sum_i r_i(x)`$. On a coordinate fiber, averaging $`w(x)+g_ix_i`$ gives the endpoint weight because $`x_i`$ ranges over all integers from zero to its endpoint. Summing the $`d`$ equalities and counting the gaps in each residue class yields

```math
 R=dCm-(d+1)\sum_{x\in D}w(x),\qquad
 g=\frac1m\sum_{x\in D}w(x)-\frac{m-1}{2},\qquad
 W=\frac{R}{m}-\frac{(d-1)(m-1)}2.
```

Two consequences will be useful. For $`0<t\le C`$ set $`F(t)=\#\{x\in D:w(x)\le t\}`$ and $`J(t)=\sum_{x\in D}(t-w(x))_+`$. The endpoint identity on the truncated downset with cap $`t`$ gives $`(d+1)J(t)\ge tF(t)`$. Since $`J'(t)=F(t)`$ almost everywhere, $`J(t)t^{-d-1}`$ is nonincreasing. Thus

```math
 F(t)\ge J(t)/t \ge \frac{m}{d+1}(t/C)^d .
```

Next suppose $`u\notin D`$ is a nonnegative integer vector of weight at most $`C-\Delta`$. For each $`x\in D`$ of weight at most $`\Delta-\epsilon C`$, add the coordinates of $`u`$ in order, each as a whole block. There must be a first exit, because $`x+u\notin D`$. If that exit is at coordinate $`i`$, the preceding point $`b=x+\sum_{j<i}u_j\mathbf e_j`$ is in $`D`$. Its $`i`$-endpoint weighs less than the exiting point, which weighs at most $`(1-\epsilon)C`$. The map to $`(i,b)`$ is injective since inside each fixed $`i`$ it is a translation. Hence

```math
 R\ge \epsilon C F(\Delta-\epsilon C).
```

## 2. Three exhaustive cases

**A.** Let $`G=\sum_i g_i\le C/32`$. By placing disjoint unit cubes at the nonnegative integer vectors of weight at most $`C`$, we obtain $`m\le (C+G)^d/(d!\prod_i g_i)`$. Now count signed integer vectors whose positive and negative parts both weigh at most $`7C/16`$. Coordinatewise nearest-integer rounding sends every point of the signed body with both caps $`T=7C/16-G/2`$ to such a vector. Rounding regions have volume one, so the count is at least the body's volume. For each choice of $`j`$ positive axes the orthant volume is $`T^d/(j!(d-j)!\prod_i g_i)`$; summing over choices gives $`\binom{2d}{d}T^d/(d!\prod_i g_i)`$. Also $`T/(C+G)\ge9/22`$. The factor $`\binom{2d}{d}(9/22)^d`$ exceeds one at $`d=2`$, where it equals $`486/484`$, and successive factors increase because their ratio is $`(4-2/(d+1))(9/22)>1`$.

There are therefore two distinct signed vectors with the same weight modulo $`m`$. Taking their positive/negative cross-sums gives two distinct nonnegative vectors of weights at most $`7C/8`$ that also collide modulo $`m`$. They cannot both belong to $`D`$. Apply the first-exit inequality with $`\Delta=C/8`$ and $`\epsilon=1/40`$ to get $`R\ge mC/[40(d+1)10^d]`$. The claimed $`A_d`$ suffices.

**B.** Suppose $`G>C/32`$ and the smallest $`g_i`$, written $`a`$, is at most $`C/(64d)`$. Let axes $`i,j`$ correspond to the largest weight $`h>C/(32d)`$ and smallest $`a`$, respectively. They are distinct. Let $`U=\min(h/2,C/16)\ge C/(64d)\ge a`$, and $`L_0=\lfloor U/a\rfloor+1`$. On a $`j`$-fiber, $`r_i(x)`$ is bounded below by the least nonnegative residue of $`C-w(x)`$ modulo $`h`$. These residues step by $`-a`$. In a block of length $`L_0`$, pairwise unreduced differences range from $`a`$ to $`U`$, and wrapped differences are at least $`h-U\ge a`$. The ordered residues thus have spacing at least $`a`$. Their average is at least $`a(L_0-1)/2\ge U/4`$. Complete blocks cover at least half of any fiber of length $`L\ge L_0`$, so its sum of $`r_i`$ is at least $`UL/8\ge CL/(512d)`$.

Set $`p=(3/4)^d/(d+1)`$. If $`\sum_x r_j(x)>pmC/16`$, then already $`R\ge pmC/(1024d)`$. Otherwise at most $`pm/2`$ points have $`r_j(x)>C/8`$. At least $`pm`$ points weigh at most $`3C/4`$, and therefore at least $`pm/2`$ have both $`w(x)\le3C/4`$ and $`r_j(x)\le C/8`$. The weight gained to each such point's $`j`$-endpoint is at least $`C/8`$, so these points belong to fibers of length at least $`L_0`$. Those fibers have total length at least $`pm/2`$, giving $`R\ge pmC/(1024d)`$. The claimed $`B_d`$ suffices.

**C.** Suppose the smallest weight $`a>C/(64d)`$. All vectors in $`D`$ then have total degree at most $`K=64d-1`$, so $`m\le\binom{K+d}{d}`$. We claim $`R\ge a/(K+1)`$. Otherwise every endpoint has weight in $`[C-R,C]`$. For $`i\ne j`$, compare the endpoints on the pure $`i`$-fiber and on the $`i`$-fiber through the unit vector $`\mathbf e_j`$. Downward closure implies $`|g_j-u g_i|\le R`$ for an integer $`u\ge0`$, and $`u\ge1`$ since $`g_j>R`$. Exchanging $`i,j`$ gives $`|g_i-v g_j|\le R`$ with $`v\ge1`$. If $`u\ge2`$, then $`g_j\ge2g_i-R`$ and $`g_i\ge g_j-R`$, contrary to $`g_i>2R`$. Thus $`u=v=1`$, and all generator weights differ pairwise by at most $`R`$.

Let $`h`$ be the largest weight and $`k=\lfloor C/h\rfloor`$, so $`1\le k\le K`$. The pure $`h`$-endpoint implies $`C-kh\le R`$. Thus $`C/a\le k+(k+1)R/a<k+1`$, and every vector in $`D`$ has degree at most $`k`$. Conversely, if a nonnegative vector of degree at most $`k`$ were missing, take a path from zero adding its unit steps. The point before the first exit is a coordinate endpoint of weight at most $`kh-a\le C-a`$, inconsistent with $`R<a`$. Hence $`D`$ is the entire degree-$`k`$ discrete simplex. Also $`k\ge2`$ as $`m>e`$.

Write $`A`$ and $`B`$ for the simplices of degrees $`k-1`$ and $`1`$. Since $`A+B\subseteq D`$, any collision between distinct vectors in $`B-A`$ would give a collision between distinct cross-sums in $`D`$. But $`B-A`$ consists of $`-A`$ and $`d`$ disjoint sets with one coordinate $`+1`$ and a negative part of degree at most $`k-1`$ in the remaining axes. Its cardinality exceeds $`|D|`$ by $`(d-1)(1-1/k)\binom{k+d-2}{d-1}>0`$. This contradiction proves the claim. Therefore $`R>C/(4096d^2)`$; the bound on $`m`$ and the claimed $`D_d`$ give $`W>0`$ in this case.

## 3. Consequences and remaining scope

For $`q=\lceil c/m\rceil`$, every Apéry vector has degree at most $`q`$: each generator weight is at least $`m+1`$ and $`C<(q+1)m`$. Thus $`m\le\binom{q+d}{d}`$, and all minimal generators are at most $`(q+1)m-1`$. For any counterexample the theorem bounds $`C/m`$, so these give explicit bounds on $`q,m`$ and on every generator at fixed $`e`$.

For the density statement, define

```math
 \alpha_d=\min\left(\frac{1}{40(d+1)10^d},\frac{(3/4)^d}{1024d(d+1)}\right).
```

If $`m>\binom{65d-1}{d}`$, Case C cannot occur, and either A or B gives $`R\ge\alpha_dmC`$. Then

```math
 \frac{c-g}{c}
 \ge \frac1e+\frac{\alpha_d C}{ec}-\frac{(d-1)(m-1)}{2ec}.
```

At fixed $`d`$, the degree count forces $`q\to\infty`$ as $`m\to\infty`$, hence $`m/c\to0`$ uniformly. The limit inferior of the left side is at least $`(1+\alpha_d)/e>1/e`$. For two generators the density is exactly $`1/2`$.
