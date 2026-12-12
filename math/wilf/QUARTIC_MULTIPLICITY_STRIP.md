# An all-conductor quartic strip and fixed-rank bands for Wilf’s inequality

**Explicit theorem.** Let $`S`$ be a numerical semigroup with embedding dimension $`e`$, multiplicity $`m`$, conductor $`c`$, and Wilf number $`W=e|S\cap[0,c)|-c`$. If $`e\ge2^{20}`$ and
```math
 \frac{e^3}{5}\le m\le \frac{e^4}{64},
```
then $`W\ge0`$, with no restriction on $`c`$. This does not cover every cubic-scale multiplicity below $`e^3/5`$ or every multiplicity above $`e^4/64`$. General Wilf remains open.

**Fixed-rank theorem.** Fix an integer $`R\ge3`$. Along a sequence with $`W<0`$, $`e\to\infty`$, $`e^{R-1}=o(m)`$ and $`m=O(e^R)`$, all but $`o(m)`$ of the canonical Apéry words are squarefree degree-$`R`$ words in the highest slab of width $`m`$. Consequently
```math
 \frac1{R!}\left(\frac{2R}{3R-2}\right)^R
 \le \liminf\frac{m}{e^R}
 \le \limsup\frac{m}{e^R}
 \le \frac1{R!}.
```
In particular this rules out a sequence of counterexamples on any strictly intermediate power scale between $`e^{R-1}`$ and $`e^R`$, for fixed $`R`$. For $`R=4`$ the necessary interval is $`[32/1875,1/24]`$; this assertion assumes $`m/e^3\to\infty`$, not $`m\sim\beta e^3`$.

## Apéry marks and a general carry budget

Put $`d=e-1`$ and choose the least-weight word in the $`d`$ nonmultiplicity generators for each residue modulo $`m`$, breaking ties by lexicographic order. These words form a divisor-closed set $`D`$ of size $`m`$. Write $`w(x)`$ for their weights, $`h_p`$ for the number of degree-$`p`$ words and $`K`$ for the maximum degree. Set $`H=c+m-1`$, $`\ell=m-1-(H\bmod m)`$, and $`H-w(x)=mk_x+u_x`$ with $`0\le u_x<m`$. Let $`\lambda_x`$ be the sum of $`x_j+1`$ over coordinates whose successor is absent in $`D`$. The endpoints $`u_x`$ permute the residues. The [pinned carry identity](https://github.com/anon5376/math-replication-lab/blob/412ba84e7240eab309cae041b04ad3ff96765bd3/math/wilf/CUBIC_MULTIPLICITY_BOUND.md#apéry-words-and-the-carry-estimate) is
```math
 W=\ell+\sum_{x\in D}\lambda_x k_x+\sum_{|y|\ge2}\eta_y,\qquad
 -\eta_y\le \left\lfloor\frac{(|y|-1)(m-1-u_y)+\ell}{m}\right\rfloor .
```
With $`J=R-1`$, replacing $`|y|-1`$ by $`J`$ in the floor costs at most $`(|y|-R)_+`$. The remaining floors are nonnegative and may be summed over all residues. With $`g=\gcd(J,m)`$, the remainders of $`Jt+\ell`$ visit each residue congruent to $`\ell\bmod g`$ exactly $`g`$ times. Therefore
```math
 \sum_{t=0}^{m-1}\left\lfloor\frac{Jt+\ell}{m}\right\rfloor-\ell
 =\frac{(J-1)m-J+g}{2}-(\ell\bmod g)\le\frac{(R-2)m}{2},
 \qquad
 W\ge\sum_x\lambda_xk_x-\frac{(R-2)m}{2}-\sum_{p>R}(p-R)h_p.
```

If $`b_{p-1}`$ is the number of degree-$`(p-1)`$ words with a child, the first unit of height at their parents gives $`T_p=(e+p-2)b_{p-1}-ph_p\ge0`$ marks. The incoming child deletions are counted with multiplicity, and different layers use different parents. For $`h_p=\binom{v+p-1}{p}>0`$, apply [condensed Macaulay, Theorem 5.10](https://arxiv.org/abs/1703.01761) to the ordinary graded monomial quotient whose standard words are divisors of this layer. It gives $`b_{p-1}\ge ph_p/(v+p-1)`$ and $`m\ge\binom{v+p}{p}`$, the latter by iteration and summation.

For $`K\ge e/2`$ and $`e\ge128\lceil\log_2m\rceil^2`$, the [pinned high-layer reserve](https://github.com/anon5376/math-replication-lab/blob/412ba84e7240eab309cae041b04ad3ff96765bd3/math/wilf/STRONGER_CUBIC_BOUND.md#covering-the-high-layers) supplies $`2\sum_{p\ge P}p h_p`$ additional marks *after* these first marks, for some integer $`e/8\le P\le e/4`$. Call these degrees high; if $`K<e/2`$ there are no high degrees. The other degrees are at most $`e/2`$.

## Proof of the explicit strip

For $`m\le e^4/64`$ and $`e\ge2^{20}`$ the reserve hypothesis holds: $`128(4\log_2e+1)^2<e`$ at $`e=2^{20}`$ and the ratio of the right to the left increases thereafter. Also the number of words of degree at most three is at most $`\binom{e+2}{3}\le17e^3/100`$.

If $`e^3/5\le m\le4e^3`$, take $`R=3`$ in the carry budget. For all nonempty $`p\ge4`$, $`v\le(24m)^{1/4}\le e/10`$. Thus in non-high degrees $`e+p-2\ge(5/2)(v+p-1)`$, and the first marks net of the debit contribute at least $`(p/2+3)h_p\ge5h_p`$. High degrees net at least $`(p+3)h_p`$ using just the reserve. At least $`3m/20`$ words have degree at least four, so $`W\ge -m/2+5(3m/20)=m/4`$.

If $`4e^3\le m\le e^4/64`$, take $`R=4`$. At least $`383m/400`$ words have degree at least four. For $`h_4=\binom{t}{4}>0`$,
```math
 t\le(3/8)^{1/4}e+3\le(783/1000)e+3\le(40/51)(e+2),
 \qquad T_4\ge(11/10)h_4.
```
The latter also holds if the layer is empty. For $`p\ge5`$, $`v\le(120m)^{1/5}\le e/4`$. In non-high degrees $`e+p-2\ge2(v+p-1)`$, giving at least $`4h_p`$ after the carry debit, and in high degrees the reserve gives at least $`(p+4)h_p`$. Thus $`W\ge-m+(11/10)(383m/400)=213m/4000`$. All numerical comparisons in this proof are rational inequalities, including the fourth-root comparison after taking fourth powers.

## Proof of the fixed-rank band

For nonempty layers $`p>R`$ the shadow parameter satisfies $`v\le V=((R+1)!m)^{1/(R+1)}=o(e)`$. This follows by monotonicity of $`\binom{v+p}{p}`$ in integer $`p`$ and comparison to $`v^{R+1}/(R+1)!`$. The high reserve applies eventually since $`m=O(e^R)`$. At the other degrees $`p>R`$ the net first marks per word are at least
```math
 R+\frac{p(e-p-2v)}{v+p-1}.
```
This is at least $`R+p/2`$ eventually (use $`V\le e/10`$), and it also tends uniformly to infinity, since it is then at least $`R+(e/3)(R+1)/(V+R)`$ once $`V\le e/12`$. At high degrees the net reserve is at least $`p+R`$ per word, and $`p\ge e/8`$. As $`W<0`$, the carry budget bounds these total net contributions by $`(R-2)m/2`$. Hence $`\sum_{p>R}p h_p=O_R(m)`$ and $`\sum_{p>R}h_p=o(m)`$. The lower-degree words number $`O_R(e^{R-1})=o(m)`$, so $`h_R\sim m`$.

The carry inequality then also bounds $`\sum_x\lambda_x k_x=O_R(m)`$. The sum of outdegrees is at most $`\sum_p p h_p=O_R(m)`$, and $`\lambda_x\ge d-\operatorname{outdeg}(x)`$. Therefore $`d|\{x:k_x>0\}|\le\sum_x\lambda_xk_x+\sum_x\operatorname{outdeg}(x)=O_R(m)`$. There are only $`O_R(e^{R-1})`$ repeated-coordinate words of degree $`R`$. The remaining distinct weights occupy the highest slab $`[H-m+1,H]`$.

Finally $`T_R<(R-2)m/2`$. Write $`h_R=\binom{t}{R}`$, and apply the first shadow bound to get $`R(e+R-2)/t\le R+T_R/h_R<(3R-2)/2+o(1)`$. Taking the limit inferior and using $`h_R\sim m`$ gives the asserted lower band endpoint. The upper endpoint is from $`h_R\le\binom{e+R-2}{R}`$.
