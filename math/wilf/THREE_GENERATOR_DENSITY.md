# Sharp asymptotic left density for three generators

Let $`S`$ be a numerical semigroup with exactly three minimal generators, multiplicity $`m`$, conductor $`c`$ and genus $`g`$. In the notation of [Zhai, Question 1](https://arxiv.org/abs/1111.2779), the limit exists and is
```math
 \lim_{M\to\infty}\ \inf_{\substack{e(S)=3\\m(S)>M}}\frac{c(S)-g(S)}{c(S)}
   =\sqrt2-1 .
```
This is a sharp asymptotic statement at three generators, not a new case of the general Wilf inequality. The proof also gives an explicit finite error term; it does not assert that the finite densities are all at least the limiting value.

## 1. One notch

Write $`S=\langle m,b,a\rangle`$ with $`m<b<a`$ and let $`C=c+m-1`$ be the maximum Apéry weight. Select for each residue modulo $`m`$ the nonnegative pair $`(x,y)`$ minimizing first $`ax+by`$ and then lexicographic order; let $`D`$ be the resulting set of $`m`$ pairs. Counting gaps by residue gives $`g=\bar w-(m-1)/2`$, where $`\bar w`$ is the mean Apéry weight. The order is invariant under translation, so every coordinate subvector of a selected point is selected as well. Such L-shaped diagrams are classical; see [Aguiló and Marijuán](https://doi.org/10.1007/s00233-013-9560-1). Here is the short shape argument for this chosen diagram.

If a minimal excluded point has both coordinates positive, its selected representative cannot share a positive coordinate: subtract that coordinate from both and a proper subvector would also be excluded. Hence its representative is zero. If there were two such exclusions $`(x,y),(x',y')`$ with $`x<x'`$ and $`y>y'`$, then the distinct pure subvectors $`(x'-x,0)`$ and $`(0,y-y')`$ would be congruent. Both are selected because they are proper subvectors of the respective exclusions. This contradicts residue injectivity. The first exclusions on the pure axes bound a rectangle, and there is at most one additional exclusion generating an upper-right notch.

## 2. One coordinate stays discrete

Replace each point $`(x,y)`$ by a vertical unit interval, converting its contribution to the distribution of weights from the single value $`ax+by`$ to a uniform interval from $`ax+by`$ to $`ax+b(y+1)`$. The new mean is $`\bar w+b/2`$ and all weights are at most $`T=C+b`$. Normalize weights by $`T`$. The columns begin at $`0,h,\ldots,(U-1)h`$, with $`h=a/T`$. A rectangle of equal column heights has mean at most $`1/2`$, since its mean is half the sum of its range endpoints. In the notched case the first $`A`$ columns have height $`Y`$, and the remaining $`U-A`$ columns height $`B`$. Their caps are
```math
 0\le B\le Y,\qquad
 Y\le 1-(A-1)h,\qquad B\le 1-(U-1)h,\qquad 1\le A<U .
```

For fixed $`B`$, the mass $`M_0`$ is affine in $`Y`$ with derivative $`A`$, and the first moment $`M_1`$ is quadratic with second derivative $`A`$. The derivative numerator $`M_1' M_0-M_1 M_0'`$ has derivative $`A M_0>0`$ wherever the mass is positive. Hence the mean is maximized at an endpoint: $`Y=B`$ (a rectangle) or the upper cap. With $`Y`$ fixed at this cap the same argument in $`B`$ gives $`B=0`$ (a rectangle on the first $`A`$ columns) or its upper cap. Zero mass at a boundary is handled by the one-sided limit. If both heights are at their caps, the mean of the tall block is $`1/2`$ and that of the short block is $`1/2+Ah/2`$. The excess over $`1/2`$ of the total mean is
```math
 \frac{Ah(U-A)B}{2[AY+(U-A)B]}.
```

Put $`z=(U-1)h`$, $`p=A/(U-1)`$ and $`j=(U-A)/(U-1)`$. The excess is bounded by $`z(1-z)/[2(2-z)]`$: after canceling the factor $`z(1-z)/2`$ the required inequality becomes $`pj(2-z)\le pY+j(1-z)`$. Both sides are affine in $`z`$. At $`z=0`$ this is $`2pj\le p+j`$ since $`0<p,j\le1`$, and at $`z=1`$ it is equality because $`Y=j`$. The bound on the excess holds at the endpoints by direct evaluation or continuity. Its maximum on $`[0,1]`$ is $`3/2-\sqrt2`$ at $`z=2-\sqrt2`$. Undoing the normalization yields
```math
 \bar w+b/2\le(2-\sqrt2)(C+b),\qquad
 \frac{c-g}{c}\ge\sqrt2-1-
       (3/2-\sqrt2)\frac{m-1+b}{c}.
```
Every selected pair has total degree at most $`\lfloor C/b\rfloor`$. The count $`m\le\binom{\lfloor C/b\rfloor+2}{2}`$ implies that $`b/C\to0`$ uniformly as $`m\to\infty`$. Since $`m<b`$, also $`c/C\to1`$. This proves the asymptotic lower bound. Smoothing the larger step too would not give an error uniformly tending to zero; the matching family below illustrates why.

## 3. An attaining family

Take integers $`t\to\infty`$ and odd $`u\ge3`$ with $`u/t\to\sqrt2`$. Define
```math
 Y=t+u,\qquad m=2t+u,\qquad b=m+2,\qquad a=u(m+1).
```
The Apéry diagram consists of $`(0,y)`$ for $`0\le y<Y`$ and $`(1,y)`$ for $`0\le y<t`$. Indeed, outside this diagram at least one of the rules
```math
 2a\ \mapsto\ ub,\qquad Yb\ \mapsto\ a,\qquad
 a+tb\ \mapsto\ 0
```
applies, decreasing the weight by $`um`$, $`(t+1)m`$, or $`(Y+1)m`$, respectively. In the last rule, only the indicated subvector is replaced; any unused summands stay in place. The reductions terminate and preserve residues. Since $`m`$ is odd and $`b=m+2`$, the diagram reaches every residue, and it has exactly $`m`$ points, one in each residue. Therefore these are the minimum weights. The representatives of $`a`$ and $`b`$ are the corresponding unit vectors, with no other representation at the same weight (any such pair would either be in the diagram and collide or would reduce to a smaller weight). They cannot be redundant; $`m`$ is minimal too.

Here $`C=(Y-1)b`$ because $`ub-a=u>0`$. Summing the two columns gives mean weight
```math
 \bar w=\frac{bY(Y-1)/2+ta+bt(t-1)/2}{Y+t}.
```
Let $`r=t/Y\to\sqrt2-1`$. Since $`a/b=u-u/b`$, dividing by $`c\sim Yb`$ and using the genus identity gives
```math
 \frac{g}{c}\longrightarrow\frac{1+2r-r^2}{2(1+r)},
 \qquad
 \frac{c-g}{c}\longrightarrow\frac{1+r^2}{2(1+r)}=\sqrt2-1,
```
where the right-hand sides use the limiting value of $`r`$. For example, $`\langle341,343,48222\rangle`$ has $`c=81{,}980`$ and $`c-g=33{,}940`$. In this family the largest generator has a positive limiting ratio to the conductor.

Related: [Fel, *Revisiting Wilf’s Question for Numerical Semigroups S3 and Inequalities for Rescaled Genera*](https://doi.org/10.3390/math13233771).
