# Wilf's inequality at bounded conductor depth

**Theorem.** There is an integer $`E`$ such that every numerical semigroup of embedding dimension $`e\ge E`$, multiplicity $`m`$, and conductor $`c\le 87m/20`$ satisfies Wilf's inequality. In particular, only finitely many numerical semigroups in this conductor region could be exceptions.

The proof does not compute $`E`$. Its only computer-assisted step is an exact rational interval certificate in three variables; no numerical semigroups are enumerated.

## 1. Apéry representatives and concentration at a single rank

Let $`S\subseteq\mathbb Z_{\ge0}`$ be a numerical semigroup, with minimal generators $`m,a_1,\ldots,a_d`$, where $`d=e-1`$. Write $`n=|S\cap[0,c)|`$ and $`W=en-c`$. The semigroup $`\mathbb Z_{\ge0}`$ is immediate, so suppose $`c>0`$. Put $`H=c+m-1`$ and $`Q=c/m`$.

The Apéry set consists of the least member of $`S`$ in each residue modulo $`m`$. Its maximum is $`H`$: $`H-m=c-1\notin S`$, and every larger integer can be decreased by $`m`$ while remaining in $`S`$. No Apéry factorization uses $`m`$. For each Apéry element choose the lexicographically least factorization in the $`a_i`$, and write $`D\subseteq\mathbb Z_{\ge0}^d`$ for these vectors. With $`w(x)=\sum_i a_i x_i`$, the map $`x\mapsto w(x)\pmod m`$ is bijective on $`D`$. Also $`D`$ is a downset: improving the weight of a divisor in its residue, or replacing a divisor by a lexicographically earlier factorization of the same weight, would make the analogous improvement to the chosen word. Each unit vector lies in $`D`$ because $`a_i`$ is a minimal generator. The **rank** of a vector is its total degree $`|x|`$.

Suppose, toward a contradiction, that there is a sequence with $`W<0`$, $`e\to\infty`$, and $`Q\le87/20`$. All limits below are along subsequences of this sequence. Take $`Q\to q`$. The rank of every vector is at most five, since $`a_i>m`$ and $`H<6m`$. Only $`O(m/e)`$ vectors have weight below $`c`$, since $`n<c/e`$. There are also only $`O(m/e)`$ nonsquarefree vectors: remove an occurrence of a repeated coordinate. The resulting word is still in $`D`$, has weight below $`c`$, and identifies the original word together with one index from its support, of size at most five.

We use the following shadow estimate. For a nonempty family $`\mathcal F`$ of $`r`$-subsets and its family $`\partial\mathcal F`$ of immediate $`(r-1)`$-subsets,

```math
|\partial\mathcal F|
\ \ge\ \frac{(r!|\mathcal F|)^{(r-1)/r}}{(r-1)!}.
```

Indeed, order the members of $`\mathcal F`$ in every possible way, obtaining $`r!|\mathcal F|`$ distinct tuples. Every coordinate-deletion projection has size $`(r-1)!|\partial\mathcal F|`$. The discrete Loomis–Whitney inequality bounds the $`(r-1)`$st power of the tuple count by the product of the projection sizes. To see this form directly, take a uniform tuple and use the entropy chain rule: the entropy after deleting coordinate $`i`$ is at least the sum of the original conditional entropies over coordinates other than $`i`$, since conditioning on fewer coordinates cannot decrease entropy. Sum over $`i`$, then bound each projection entropy by the logarithm of its support size.

A positive limiting share of the $`m`$ vectors must be squarefree top words of some rank $`r\ge1`$, where **top** means having weight in $`[c,H]`$. Every immediate parent is below $`c`$, because the removed generator exceeds $`m`$. For $`r\ge2`$, applying the shadow estimate to that positive share and using $`n=O(m/e)`$ shows that $`m=\Omega(e^r)`$. The same conclusion for $`r=1`$ follows from $`m\ge e`$, since $`D`$ contains zero and the $`d`$ unit vectors. The ambient number of squarefree words of rank $`r`$ gives $`m=O(e^r)`$. After taking limits of the five rank shares, only this rank can have a positive share. Consequently, for the family $`\mathcal F`$ of canonical squarefree top words of this rank,

```math
|\mathcal F|=(1-o(1))m,\qquad
\frac{m}{\binom{d}{r}}\longrightarrow\rho\in(0,1].
```

All chosen weights are distinct integers, so these top weights omit only $`o(m)`$ positions of the consecutive grid $`[c,c+m-1]`$. Their offsets $`u=w/m-Q`$ have limiting uniform distribution on $`[0,1]`$. For $`r\ge2`$, the genuine immediate parents alone cost at least $`(r\rho^{-1/r}-o(1))m/e`$ members of the left part $`S\cap[0,c)`$. In particular $`q\ge r\rho^{-1/r}`$ and $`r\le4`$.

## 2. Low ranks and the semicircle obstruction

### A carry estimate

For $`x\in D`$ write $`H-w(x)=mk_x+u_x`$ with $`0\le u_x<m`$. The $`u_x`$ run through all residues, and $`k_x`$ is the number of translates $`w(x)+jm<c`$ with $`j\ge0`$. Thus $`n=\sum_x k_x`$. Define

```math
\lambda_x=\sum_{i:x+\mathbf e_i\notin D}(x_i+1),\qquad
h_j=|\{x\in D:|x|=j\}|.
```

We will use the finite inequality

```math
W\ge \sum_{x\ne0}\lambda_x k_x-\sum_{j\ge3}(j-2)h_j. \tag{1}
```

Here is a derivation. Write $`H=mL+r_0`$, $`0\le r_0<m`$, and set $`\ell=m-1-r_0`$. For a word $`y`$ of rank $`j\ge2`$, summing the deficits of its parents with multiplicities $`y_i`$ gives $`H+(j-1)(H-w(y))`$. Consequently,

```math
\sum_i y_i k_{y-\mathbf e_i}
=L+(j-1)k_y+\eta_y,\qquad
\eta_y=\frac{r_0+(j-1)u_y-\sum_i y_i u_{y-\mathbf e_i}}{m}.
```

Terms with $`y_i=0`$ are omitted. When summed over $`y`$, the left coefficient on $`k_x`$ is $`d+|x|-\lambda_x`$ for $`x\ne0`$. Cancelling the degree terms against the right-hand side, and using $`k_0=L`$, gives $`W=\ell+\sum_{x\ne0}\lambda_xk_x+\sum_y\eta_y`$. Since each parent remainder is at most $`m-1`$,

```math
-\eta_y\le
\left\lfloor\frac{(j-1)(m-1-u_y)+\ell}{m}\right\rfloor
\le (j-2)+\left\lfloor\frac{m-1-u_y+\ell}{m}\right\rfloor .
```

The last floors, summed over all $`m`$ remainders, total $`\ell`$. This proves (1).

For rank one concentration, the rightmost penalty in (1) and $`h_2`$ are $`o(m)`$, with $`m=O(e)`$. If a non-multiplicity generator lies below $`c`$, its unit vector has $`k_x\ge1`$ and $`\lambda_x\ge e-2h_2`$: all rank-two children together use at most $`2h_2`$ parent occurrences. This pays the penalty. If no such generator lies below $`c`$, there is no word of rank at least two, because it would have a nonzero low divisor and hence a low generator. Then (1) also gives $`W\ge0`$. Thus rank one is impossible.

For rank two concentration let $`P=\partial\mathcal F`$ be the set of singleton parents. They have $`k_x\ge1`$, and $`\sum_{x\in P}\lambda_x\ge e|P|-2h_2`$ by the same parent count. The shadow estimate and (1) now give

```math
W/m\ge 2\rho^{-1/2}-2-o(1).
```

Thus a negative sequence at rank two would require $`\rho=1`$.

### Semicircle laws from the top grid

Choose $`r`$ generator indices independently, uniformly from $`\{1,\ldots,d\}`$. The probability that they are distinct and form a member of $`\mathcal F`$ tends to $`\rho`$. Conditioned on that event, the normalized sum is asymptotically uniform on the top grid. Center the interval at $`Q+1/2`$ and exponentiate at frequency $`\pi`$. A subsequential weak limit of the single-generator phases

```math
\exp\!\left(i\pi\left(a_i/m-(Q+1/2)/r\right)\right)
```

is a unit-circle law with the property that the product of $`r`$ independent copies dominates $`\rho`$ times the uniform probability on the semicircle with arguments $`[-\pi/2,\pi/2]`$. This follows by testing against nonnegative continuous functions, since the product map is continuous on the compact circle. The independence is for the ambient samples, not for the selected words.

For rank two with $`\rho=1`$ the product law is exactly this uniform semicircle. For the single phase $`Z`$, its second moment must then vanish and $`|\mathbb E Z|^2=2/\pi`$. Rotate $`Z`$ to make its mean real. Cauchy–Schwarz gives $`|\mathbb E Z|^2\le\mathbb E(\operatorname{Re}Z)^2=1/2`$, a contradiction. Thus only ranks three and four remain.

### Four moments in ranks three and four

The semicircle domination just described is impossible at the respective thresholds

```math
R_3=457/500,\qquad R_4=907/1000. \tag{2}
```

To prove this, let $`R`$ be the threshold for the rank $`r`$, $`A=2R/\pi`$, $`B=1-R`$, $`\Delta=B^{1/r}`$, and $`s_j=\mathbb E Z^j`$. The first four moments of the uniform semicircle, and the residual measure of mass $`B`$, give

```math
|s_1^r-A|\le B,\qquad |s_3^r+A/3|\le B,\qquad |s_2|,|s_4|\le\Delta.
```

For $`a>B>0`$, each branch of $`|z^r-a|\le B`$ lies inside the disk at the corresponding $`r`$th root of $`a`$, of radius $`a^{1/r}-(a-B)^{1/r}`$. Indeed, the sum of the absolute nonconstant terms of the binomial series for $`(1+w)^{1/r}`$ at $`|w|\le B/a`$ is at most $`1-(1-B/a)^{1/r}`$. The same holds for centers at the roots of $`-a`$ after rotation. Write

```math
c_1=A^{1/r},\quad c_3=(A/3)^{1/r},\quad
l_1=(A-B)^{1/r},\quad l_3=(A/3-B)^{1/r}.
```

Rotate the single phase by an $`r`$th root of unity to center the disk of $`s_1`$ at $`c_1`$, then conjugate if necessary. The disk of $`s_3`$ is centered at $`c_3 e^{i\phi}`$, with $`\phi=\pi/3,\pi`$ in rank three, and $`\phi=\pi/4,3\pi/4`$ in rank four. For a real angle $`z`$, put

```math
\begin{aligned}
\mathcal P(z)&=-12\cos z+8\cos(2z)-4\cos(3z)+\cos(4z),\\
\mathcal T(z)&=-7\cos z+2\cos(3z)-\cos(4z).
\end{aligned}
```

These are at least $`-7`$ and $`-6`$ respectively. For $`x=\cos z`$, the shifted polynomials are $`\mathcal P+7=8x^2(x-1)^2`$ and $`\mathcal T+6=(1-x)(8x^3-8x+5)`$, and $`x^3-x\ge-2/(3\sqrt3)`$ on $`[-1,1]`$.

In the smaller phase branch use $`\mathcal P(\arg Z-\alpha)`$ with $`\alpha=\phi/4`$. The first and third disk-center projections are both positive with factor $`\cos\alpha`$. In the larger phase branch use $`\mathcal T(\arg Z-\alpha)`$ with $`\alpha=(\phi-\pi)/4`$. The two projections have opposite signs with that factor. Taking the radii into account bounds the respective expectations above by

```math
\begin{aligned}
&(1-\cos\alpha)(12c_1+4c_3)-12l_1-4l_3+9\Delta,\\
&(1-\cos\alpha)(7c_1+2c_3)-7l_1-2l_3+\Delta .
\end{aligned}
```

Both contradict the pointwise bounds. For clarity, the rational constants used in checking this are listed here; the upper bounds on $`c_1,c_3,\Delta`$ and lower bounds on $`l_1,l_3`$ can be checked by squaring and multiplying, using $`333/106<\pi<355/113`$.

| Rank | $`c_1<`$ | $`c_3<`$ | $`l_1>`$ | $`l_3>`$ | $`\Delta<`$ | $`\cos\alpha`$ lower in the two branches |
|---|---:|---:|---:|---:|---:|---:|
| 3 | .835 | .579 | .7915 | .47615 | .44141 | .96592, 1 |
| 4 | .872 | .663 | .834 | .5615 | .5523 | .98, .98 |

The cosine bounds follow from the degree-six alternating Taylor lower bound at the rational upper arguments for $`\pi/12`$ and $`\pi/16`$. These inequalities, verified in the companion, prove (2), so $`\rho<R_r`$ for each remaining rank.

## 3. The first large ball and height budgets

For a real number $`T<q`$ let $`B(T)`$ be the set of residues whose actual least semigroup member weighs at most $`Tm`$. For fixed $`T<q`$ this ball lies below $`c`$ eventually and has $`O(d^{r-1})`$ elements. Pass to convergent normalized sizes $`|B(T)|/d^{r-1}`$ for all rational $`T<q`$, and let $`t`$ be the infimum of rational cutoffs with positive limiting normalized size.

Below $`(r-1)m`$ a witness uses at most $`r-2`$ non-multiplicity letters, so the number of residues is $`O(d^{r-2})`$. At the other end, each selected word in a fixed initial top interval has an immediate parent of weight at most $`(r-1)(q+u+o(1))m/r`$, by averaging its parents. Each parent has at most $`d`$ extensions, so this interval supplies a quadratic-size seed for $`r=3`$ or a cubic-size seed for $`r=4`$. Letting the initial interval shrink gives

```math
r-1\le t\le (r-1)q/r<q.
```

For any fixed positive margin, all but $`o(m)`$ selected top words have all immediate parents of normalized weight at least $`t-\text{margin}`$: earlier balls are smaller than order $`d^{r-1}`$, and each parent has at most $`d`$ extensions. We now show they also have a generator of normalized weight at least $`q-t-\text{margin}`$.

Choose a rational seed cutoff $`T`$ strictly between $`t`$ and $`q`$, sufficiently close to $`t`$. For the set $`A_{\rm low}`$ of primitive residues whose weights are strictly less than $`c-Tm`$, the sum $`B(T)+A_{\rm low}`$ lies below the conductor. Therefore $`|B(T)+A_{\rm low}|/|B(T)|=O(1)`$. The Plünnecke–Petridis estimate gives $`|rA_{\rm low}|=O(d^{r-1})`$. To recall the needed estimate, for finite $`B,A`$ choose nonempty $`X\subseteq B`$ minimizing $`K=|X+A|/|X|`$. Enumerate a finite translate set $`C`$ as $`c_i`$ and let $`X_i`$ consist of the $`x`$ whose translations $`x+c_i`$ enter $`X+C`$ for the first time at index $`i`$. In $`X+A+C`$ the increment at index $`i`$ has size at most $`|X+A|-|(X\setminus X_i)+A|\le K|X_i|`$. Summing proves $`|X+A+C|\le K|X+C|`$, and iterating with $`C=(j-1)A`$ gives $`|X+jA|\le K^j|X|`$. A translate of $`jA`$ is included. The empty-$`A_{\rm low}`$ case is immediate.

At most $`o(m)`$ accepted words can therefore use only the cheap primitives: their residues are distinct. Set $`h=q-t`$. Throughout the proof the resulting inequalities may be read in the limit, after first using fixed margins as above. They are

```math
\text{every immediate parent weighs at least }t,\qquad
\text{some generator weighs at least }h,\qquad
\text{every generator weighs at most }h+u. \tag{3}
```

The last upper bound comes from the complementary parent. A statement with a strict offset cutoff is first used with a fixed shorter interval. The limiting offset law is continuous, so this never counts an atom at an offset boundary.

Let $`P=\partial\mathcal F`$ be the actual immediate-parent family. Each parent below $`c`$ contributes its weight and any further $`m`$-translates that are still below $`c`$. Different parents account for disjoint progressions since their residues are different. If deleting a generator of normalized weight $`b`$ from a word at offset $`u`$ leaves two or more translates, call the deletion **tall**. This happens exactly when $`b>1+u`$. The first height of each parent already costs at least $`(r\rho^{-1/r}-o(1))m/e`$. Write

```math
s=q-r\rho^{-1/r}.
```

The number of parents of height at least two is at most $`(s+o(1))m/e`$. Within a generator class of limiting proportion $`p`$, each such parent can serve at most $`(p+o(1))d`$ extensions. Thus the corresponding tall-deletion incidence budget, divided by $`m`$, is at most $`sp`$.

## 4. Cubic ranks up to conductor ratio four

In rank three, $`q>3`$ by the first shadow cost and (2). For $`q\le4`$ put

```math
b=(q-3)/2,\qquad v=t/2-1,\qquad \theta=h-1=2b-2v .
```

Then $`0<b\le1/2`$, $`0\le v\le2b/3`$, and $`\theta\ge v`$. Use the nested classes of normalized generator weights at least $`1+\theta`$ (high) and at least $`1+v`$ (upper), of limiting fractions $`p\le U`$. Form both classes with the same fixed downward margin, take subsequential fractions, and let the margin decrease to zero; this includes boundary atoms and preserves nesting. Every selected triple, except for a negligible fraction, contains a high vertex and at least two upper vertices, by (3).

There is one tall deletion for $`u<b`$, since otherwise $`q+u\le3(1+u)`$. Before $`\theta`$ a high generator is tall; afterward any tall generator is high. Thus there is a tall high deletion throughout $`u<\max(b,\theta)`$. Before $`v`$ both upper choices are tall, and between $`v`$ and $`b`$ any tall generator is upper. Also every generator weighs at least $`2t-q-u`$, by (3) or by summing its two containing pairs. Thus all three are tall when $`u<2v-b`$. The forced tall incidences give

```math
s\ge \max(b,\theta)+v+(2v-b)_+
\ge\max(2b-v,3v,3b/2). \tag{4}
```

In particular $`\rho\ge(12/13)^3`$. Here and below $`x_+=\max(0,x)`$. The ambient capacities, normalized by $`m`$, of exactly one high, exactly two upper, and the pattern high–middle–outside-upper are

```math
C_H=\frac{3p(1-p)^2}{\rho},\qquad
C_U=\frac{3U^2(1-U)}{\rho},\qquad
C_J=\frac{6p(U-p)(1-U)}{\rho}.
```

They count possible triples, and are only upper bounds for the actual selected types. In $`u<\theta`$ every high beyond the first is also tall. In $`u<v`$ every upper beyond the second is also tall. This gives

```math
sp\ge \max(b,\theta),\qquad sp+C_H\ge\max(b,\theta)+\theta,\qquad
sU\ge b+v,\qquad sU+C_U\ge b+2v. \tag{5}
```

There is one extra linked inequality. Before $`v`$ an accepted triple uses at least one tall high and two tall upper memberships. It has *exactly* these baseline memberships only in the pattern counted by $`C_J`$. Otherwise it adds a high or upper membership. Add the full baselines from (5) and count these extra memberships to obtain

```math
s(p+U)+C_J\ge \max(b,\theta)+b+2v. \tag{6}
```

A tall high deletion is counted twice as a membership, on both sides of (6). The separate excesses in (5) are not added to (6).

Here $`p\ge b/s\ge1/2`$. For fixed $`b,p,U`$, each left-hand side of (5)–(6) increases with $`\rho`$ on the admissible range. For the two single-class capacity terms the relevant derivative signs reduce to

```math
\rho^{2/3}-3(1-p)^2>0,\qquad \rho^{2/3}-3U(1-U)>0.
```

For the joint term use $`6p(U-p)(1-U)\le(3/2)p(1-p)^2\le3p/8`$. Thus increase $`\rho`$ to $`R_3`$ and then further increase $`s`$ to $`s_0=2b-9/100`$, which weakens all constraints. The latter follows from $`3R_3^{-1/3}>309/100`$. Let $`C=3/R_3`$ and put

```math
H_0=s_0p+Cp(1-p)^2,\qquad
U_0=s_0U+CU^2(1-U),\qquad
J_0=s_0(p+U)+2Cp(U-p)(1-U).
```

A solution must have $`s_0>0`$, $`s_0p\ge b`$, and $`J_0\ge3b`$. Substituting $`\theta=2b-2v`$ in (4)–(6) gives in addition

```math
\max\!\left(0,\frac9{100},b-\frac{s_0p}{2},\frac{3b-H_0}{2},b-\frac{H_0}{4}\right)
\le
\min\!\left(\frac{2b}{3},s_0U-b,\frac{U_0-b}{2},\frac{s_0}{3},\frac{J_0-2b}{2}\right).
\tag{7}
```

### Exact interval certificate

The accompanying [exact verifier](verify_bounded_depth.py) excludes (7) on the compact region $`0\le b\le1/2`$, $`1/2\le p\le U\le1`$ by rational bisection. Its short rule is as follows. For a closed box first discard impossible ordering or tighten the endpoints for nesting. Use the upper endpoint of $`b`$ to bound $`s_0`$ from above. Unless the box already violates $`s_0>0`$, bound every nonnegative factor in $`s_0p,s_0U,H_0,U_0,J_0`$ by its upper endpoint. In particular the independent safe bounds for $`U-p`$ and $`1-U`$ are $`U_{\rm hi}-p_{\rm lo}`$ and $`1-U_{\rm lo}`$. Discard a box if these upper bounds violate $`s_0p\ge b`$ or $`J_0\ge3b`$ even at $`b_{\rm lo}`$. In (7) lower-bound the left using $`b_{\rm lo}`$ and the upper bounds for subtracted terms. Upper-bound the right using $`b_{\rm hi}`$ for its positive $`b`$ term, $`b_{\rm lo}`$ for its negative ones, and the already computed upper bounds. A strict gap discards the box. Otherwise bisect a widest coordinate into two closed boxes. These are covering operations and exact one-sided bounds; no tolerance or floating-point search is used. The certificate terminates after 300,849 visited boxes, with maximum depth 31 and no unresolved box. Thus rank three is impossible in this range.

## 5. Cubic ranks from 3.92 through 4.35

This second cubic argument overlaps the first and uses only a scalar polynomial certificate. Work in $`98/25\le q\le87/20`$ and put

```math
k=3\rho^{-1/3},\qquad s=q-k,\qquad
B=(q-3)/2,\qquad v=(t-2)/2,\qquad \theta=h-1.
```

By (2), $`k>309/100`$. We also have $`k\le7/2`$. If $`\theta\ge1`$, every top offset has a tall high deletion, giving $`s\ge1`$ and $`k\le q-1<7/2`$. If $`\theta<1`$, the initial one- and two-tall strips give $`s\ge\max(B,\theta)+v\ge3(q-3)/4`$: the second inequality follows from $`\theta=q-3-2v`$ by minimizing the maximum of two lines. It gives $`k\le(q+9)/4<7/2`$. The strip for three tall deletions now yields

```math
s\ge B+v+[t-(q+1)/2]_+\ge 3t/2-3,\qquad
\theta\ge C_0:= (q+2k-9)/3 .
```

These lengths lie in the top interval where used, because $`q<5`$ and $`t\le2q/3`$. In particular $`0<C_0<1`$.

Use the high class of proportion $`p`$ as above. There is one tall high for $`u<B`$. Before $`C_0`$ all high vertices are tall, so the second high occurs except for the exactly-one-high type, and the third except for the one-or-two-high types. Consequently

```math
sp\ge B+
\left[C_0-\frac{3p(1-p)^2}{\rho}\right]_+
+\left[C_0-\frac{3p(1-p)}{\rho}\right]_+.
```

This is valid even if $`C_0>B`$: the extras subtract a baseline high on that remaining part before charging. From $`sp\ge B`$ and $`s<q-3=2B`$ we have $`p>1/2`$. Dropping positive parts by their arguments gives both necessary conditions

```math
R_j(q,k,p):=(q-k)p-B-jC_0+\frac{k^3}{9}p(1-p)(j-p)\ge0,\qquad j=1,2 .
\tag{8}
```

The $`k`$-derivatives are negative for this range: they are bounded by $`-p-2j/3+(49/12)M_j`$, with $`M_1=4/27`$, $`M_2=2/5`$, since $`p(1-p)(2-p)\le2/(3\sqrt3)<2/5`$. Thus relax by taking $`k=309/100`$. The $`q`$-slopes of the relaxed $`R_1,R_2`$ are $`p-5/6`$ and $`p-7/6`$. Here are short algebraic certificates, whose rational comparisons appear in the companion.

* For $`p\le5/6`$, bound $`R_1`$ by its value at $`q=98/25`$. Writing $`x=p-1/2`$ gives $`p(1-p)^2=1/8-x/4-x^2(1/2-x)\le1/8-x/4-x^2/6`$. The resulting concave quadratic has negative maximum.
* For $`5/6\le p\le17/20`$, bound $`R_1`$ using $`q=5`$ (a further upper bound since the slope is nonnegative). It increases with $`p`$ on this interval and is negative at $`17/20`$.
* For $`p\ge17/20`$, use $`R_2`$ at $`q=98/25`$. It is concave in $`p`$, and both its value and derivative at $`17/20`$ are negative.

This contradicts (8) and completes the cubic ranks.

## 6. Rank four and the narrow generator interval

Now $`r=4`$; necessarily $`q>4`$ by (2). Put

```math
k=4\rho^{-1/4},\quad s=q-k,\quad b=(q-4)/3,\quad
\theta=h-1,\quad z=\max(b,\theta).
```

Here $`0\le\theta\le q-4<1`$. If at most $`j`$ generators of a selected word are tall, each of these costs at most $`h+u`$ and each of the others costs at most $`1+u`$, by (3) and the tall threshold. Therefore $`u\ge b-j\theta/3`$. Including the guaranteed high before $`\theta`$, the tall incidences ending in the first $`z`$ of the top interval, divided by $`m`$, are at least

```math
I=z+\sum_{j=1}^3(b-j\theta/3)_+
\ge\max(2b,\ b+2z/3). \tag{9}
```

For the first bound keep the first two terms without their positive parts and use $`z\ge\theta`$; for the second keep just the first. Use limiting parent counts $`P_0=\lim e|P|/m`$ and $`g=\lim e|G|/m`$, where $`G\subseteq P`$ consists of the parents of height at least two. These limits exist after further passage. Counting parent translates gives $`P_0+g\le q`$, hence $`g\le s`$, and (9) gives $`g\ge I>0`$. The quartic moment bound certifies $`k>C_4=4.0988`$. Since $`g\ge2b`$, we may restrict to $`4.29\le q\le4.35`$.

Average these incidences over $`G`$. Some one tall parent has at least $`(I/g-o(1))d`$ selected extensions into the first $`z+o(1)`$ of the top grid. Their generator weights all lie in a single real interval of normalized width $`z+o(1)`$ because the parent is fixed. A selected top word using only generators in that interval has its sum in an interval of width at most $`4z+o(1)`$. There can be at most $`\min(1,4z)m+o(m)`$ such words, since the actual selected integers are distinct. On the other hand, any single outside generator occurs in at most $`|P|`$ selected words: deleting it gives an injective map to its complementary parent. Consequently

```math
(1-4z)_+\le P_0(1-I/g)\le (q-g)(1-I/g),\qquad
g\ge I+\frac{g}{q-g}(1-4z)_+ . \tag{10}
```

The right-hand side is bounded below by $`2b+\frac{g}{q-g}(1-6b)`$. Indeed, for $`z\le 3b/2`$ use $`I\ge2b`$ and the decreasing cutoff term. For $`z\ge 3b/2`$ use $`I\ge b+2z/3`$; its slope dominates the maximal decrease in the cutoff term, because $`g\le q-C_4\le.2512`$ implies $`4g/(q-g)<2/3`$. At $`z=3b/2`$ the cutoff is positive since $`q\le4.35`$. Thus (10) implies

```math
f_q(g):=(g-2b)(q-g)-g(1-6b)\ge0.
```

But $`f_q`$ is increasing for $`0\le g\le q-C_4`$: its derivative is $`q-1+8b-2g>0`$. Substitution yields

```math
f_q(g)\le f_q(q-C_4)
=2q^2-(9+5C_4/3)q+35C_4/3-C_4^2.
```

This convex polynomial is strictly negative at $`q=4.29`$ and $`q=4.35`$ by exact rational substitution, hence on their full interval. This last contradiction excludes rank four.

## 7. Conclusion and reproducibility

All ranks in any unbounded-embedding-dimension sequence with $`c/m\le87/20`$ have now been excluded. Compactness of this closed conductor-ratio range and the subsequence argument therefore give the claimed $`E`$. At any fixed $`e<E`$ in the same region, the rank bound gives $`m=|D|\le\binom{e+4}{5}`$. Thus $`m`$ and $`c`$ range over finite sets, and only finitely many semigroups can occur: each is determined by its finite left part and the inclusion of all integers from its conductor onward. This proves the finiteness assertion, without deciding those remaining cases.

To reproduce the exact scalar and interval checks, place the companion script alongside this document and run:

```text
python3 verify_bounded_depth.py
```

The conjecture originates in Herbert S. Wilf, “A circle-of-lights algorithm for the ‘money-changing problem’,” *American Mathematical Monthly* **85** (1978), 562–565. The standard sumset argument in Section 3 is the minimal-growth proof of Plünnecke's inequality due to Giorgis Petridis, [*New Proofs of Plünnecke-type Estimates for Product Sets in Groups*](https://arxiv.org/abs/1101.3507), Combinatorica **32** (2012), 721–733. Section 1 uses the discrete Loomis–Whitney projection inequality, with its entropy proof given there. All other estimates needed for the stated conductor range are included above or checked in exact rational arithmetic by the companion.

