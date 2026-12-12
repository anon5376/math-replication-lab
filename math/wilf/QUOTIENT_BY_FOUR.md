# Five generators with a two-generator quotient by four

**Theorem.** Suppose $`S`$ has five minimal generators and $`S/4=\{x\in\mathbb N:4x\in S\}`$ has two minimal generators. Then $`S`$ satisfies Wilf’s inequality at every conductor and multiplicity. This is not a proof for arbitrary five-generator semigroups.

Write $`T=S/d=\langle M,v\rangle`$, $`v>M`$, $`\gcd(M,v)=1`$. We use $`d=4`$ here and $`d=5`$ in the [companion proof](QUOTIENT_BY_FIVE.md). The cases $`m\le30`$ are from the [earlier exact verification](https://github.com/anon5376/math-replication-lab/blob/f5147bfb2276f362ff344c1032f9d9a0673ff37f/math/wilf/depth-eight/README.md). Let $`F=Mv-M-v`$ be the Frobenius number of $`T`$; its genus is $`(F+1)/2`$. See [Ojeda and Rosales](https://arxiv.org/abs/2605.14775) for related fixed-quotient constructions. No priority claim is made here.

## Coset identities and rectangle bounds

Let $`\alpha_i`$ be the minimum of $`S`$ in class $`i\bmod d`$, with $`\alpha_0=0`$. That class is $`\alpha_i+dI_i`$ where $`I_i`$ is a normalized ideal containing $`T`$. Put $`\tau_i=F-F(I_i)`$, $`\delta_i=|I_i\setminus T|`$, $`Y=\max_i(\alpha_i-d\tau_i)`$ and $`t_i=\max(0,(\alpha_i-Y)/d)`$. Thus $`0\le t_i\le\tau_i\le F+1`$ and $`Y\ge0`$. Counting gaps by class gives
```math
 c=dF+Y+1,\qquad
 g=d(F+1)/2-\sum_i\delta_i+\sum_i\alpha_i/d-(d-1)/2.
```
Writing $`W=4c-5g`$, these imply
```math
 W=\frac{3d}{2}F+\frac32+\frac{5-d}{d}Y
       -\frac5d\sum_{i>0}(\alpha_i-Y-d\delta_i).
```

When the ideal has $`K_i`$ starts, it is a union of that many translates of $`T`$; one start is zero. By two-generator symmetry the set $`J_i=\{t:F-t\notin I_i\}`$ consists of the $`t\in T`$ for which every start $`s`$ satisfies $`t+s\in T`$. Its least value is $`\tau_i`$ and $`|T\setminus J_i|=\delta_i`$. Write $`t=xM+jv`$, $`x\ge0`$ and $`0\le j<M`$. A start in $`T`$ imposes no constraint. A gap start is uniquely $`uv-bM`$ with $`1\le u<M`$ and $`1\le b<v`$, and excludes exactly the rectangle $`j<M-u,\ x<b`$. Thus the union has nonincreasing heights $`H_j`$ with at most $`p_i=K_i-1`$ positive plateaus, and $`\delta_i=\sum_jH_j`$, $`\tau_i=\min_j(MH_j+jv)`$.

Put $`s=t_i/v`$. Each row height is at least $`(v/M)(s-j)_+`$. This gives the discrete bound $`\delta_i\ge(v/M)G(s)`$, $`G(s)=\sum_{j\ge0}(s-j)_+`$. For $`p_i>0`$ it also gives
```math
 \delta_i\ge\frac{v}{2M}(1+1/p_i)s^2 .
```
For this second bound, cut the plateau widths at $`s`$ and compare each constant-height rectangle with the sloping line. A plateau of width $`w`$ exceeds the line’s integral by at least $`vw^2/(2M)`$, and their widths sum to $`s`$. Cauchy’s inequality proves the claim. When $`K_i=1`$ the ideal is $`T`$. Finally
```math
 t_i\le \bigl(M-\lceil M/K_i\rceil\bigr)v.
```
In the cyclic ordering by steps of $`v`$ modulo $`M`$, the largest gap between the $`K_i`$ start sites has length at least $`\lceil M/K_i\rceil`$. The last site before its next start requires at least that length minus one steps from every start. Those starts have nonnegative weights, giving the asserted Frobenius cap.

## Quotient by four: easy cases

If $`M\le7`$, then $`m\le4M\le28`$. Otherwise, any outsider $`b<4v`$ suffices: $`t_i<v`$ for its class, and for the other classes $`t_j-\delta_j\le\tau_j-\delta_j\le(F+1)/2`$, since $`J_j`$ contains nothing below $`\tau_j`$. The genus identity gives $`W\ge6F+3/2-5[(F+1)+v]=(M-6)v-M-7/2>0`$. If $`4\nmid m`$, choose $`b=m<4v`$. If $`4v`$ is decomposable, some summand of a primitive factorization is an outsider; an all-divisible factorization contradicts primitivity in $`T`$. In the remaining case $`m=4M`$ and $`4v`$ are both primitive. There are exactly three outsiders, at least one odd.

## Three outsiders in one odd class

Write the outsider weights as $`a,a+4u,a+4w`$ and $`B=\{0,u,w\}`$. In the class of $`ka`$, $`I_k=T+kB`$ for $`k=0,1,2,3`$: blocks of four outsiders can be absorbed into $`4T`$. The genus identity becomes $`2W=12F+3-15a+8Y+10\sum\delta_i`$. The start counts are at most $`3,6,10`$, and the rectangle bounds give $`\delta_i/v\ge f_i(\tau_i/v)/M`$ with $`f_1(s)=3s^2/4`$, $`f_2(s)=3s^2/5`$, and $`f_3(s)=\max(5s^2/9,G(s))`$.

Set $`L=M-\lceil M/10\rceil`$, $`x=a/v`$ and $`y=Y/v`$. Then $`y\ge\max(0,3x-4L)`$ and $`\tau_i/v\ge(ix-y)/4`$. Use supporting tangents to $`f_i`$ at $`iL/3`$, with slopes $`d_1=L/2`$, $`d_2=4L/5`$, and $`d_3=10L/9`$ or $`L`$ on the active branch. The resulting affine lower bound for $`W/v`$ has respective coefficients $`A=-15/2+(5/(4M))\sum i d_i<0`$, $`B=4-(5/(4M))\sum d_i>0`$, and $`A+3B>0`$. Thus its minimum is at $`(x,y)=(4L/3,0)`$ and
```math
 W/v\ge 6(M-1)-10L+
 \frac5M\left[(1/12+4/15)L^2+\max(5L^2/9,L(L+1)/2)\right]
 -(6M-3/2)/v.
```
Dropping the second branch of the maximum and using $`L\le.9M`$ gives $`W/v>(267/400)M-12`$, positive for $`M\ge18`$. For $`8\le M\le17`$ the displayed lower bound is nonnegative above the verifier’s respective cutoffs $`213,119,87,20,19,19,19,18,18,17`$.

In the remaining 225 coprime pairs, failure would impose $`15a>12F+3`$ and $`9a<20F+29`$, from the identity and $`Y\ge3a-4(F+1)`$. Enumerate all odd $`a`$ and integer $`Y`$ meeting these and the three Frobenius caps. For every $`\tau_i\ge t`$ the first $`\lceil t/v\rceil`$ rows must be covered; a minimum-area relaxation partitions them into at most $`p_i`$ plateaus and assigns height $`\lceil(t-jv)/M\rceil`$ at each plateau’s starting row $`j`$. The finite dynamic program minimizes the area over those partitions. Substitution in $`2W`$ checks 38,078,471 tuples and the minimum lower bound is 20. This enumerates a containing region of integer parameters, not individual semigroups.

## Mixed outsider classes

Zero-sum blocks can be absorbed into $`4T`$. Up to reversing the odd classes the possible outsider patterns and start-count bounds $`(K_1,K_2,K_3)`$ are:

| Outsider classes | Start counts | Coupled minima used |
|---|---|---|
| 1,1,2 | 2,4,6 | $`\alpha_3=\alpha_1+\alpha_2`$ |
| 1,1,3 | 3,4,5 | $`\alpha_2=2\min(\alpha_1,\alpha_3)`$ |
| 1,2,2 | 1,3,3 | None |
| 1,2,3 | 3,3,3 | None |

The counts follow by listing zero-sum-free words of lengths 1, 2 and 3. The first identity follows from minima $`a,\min(b,2a),\min(a+b,3a)`$ for least class-1 atom $`a`$ and class-2 atom $`b`$. In the second pattern class 2 requires at least two odd atoms and twice the least odd atom attains it. The identities impose $`t_3\ge t_1+t_2`$, respectively $`t_2\ge2\min(t_1,t_3)`$.

Completing the rectangle square shows $`t_i-\delta_i\le(Mv/2)(1-1/K_i)`$. With $`C_*=5\sum_i1/K_i-3\ge11/12`$ this gives $`2W\ge(C_*M-12)v-12M+3>0`$ for $`M\ge27`$. For $`8\le M\le26`$ use $`z=t_i/v`$, $`n=\lceil z\rceil`$. The compulsory rows give
```math
 2M(t_i-\delta_i)/v\le 2Mz-2nz+n^2-Q(n,p_i),
```
where $`Q(n,p)`$ is the minimum sum of squared widths in a partition of $`n`$ into at most $`p`$ nonempty blocks (balanced widths). Indeed sum of width times starting position is half of $`n^2`$ minus the sum of squared widths. The resulting affine functions on each grid cell have nonnegative slopes; the value at an integer dominates the right-hand limit. For the sum constraint choose the upper integer endpoint of $`z_3`$ and optimize the remaining linear form on a rectangle cut by an integral sum. For the double constraint, optimize each of $`z_2\ge2z_1`$ and $`z_2\ge2z_3`$ with $`z_2`$ at its upper integer cell endpoint; the remaining boundary vertices are half-integral. Thus a half-grid maximum $`h`$ upper bounds the sum of the three envelopes. In $`2MW\ge[12M(M-1)-5h]v-12M^2+3M`$ the slope is positive in all 76 cases, reducing to 63 small coprime pairs.

The exact integer-area dynamic program from the previous case eliminates all but five tuples of $`(M,v,\mathrm{pattern})`$ before adding residue conditions. In those, the negative lower bound limits $`Y`$, and the verifier enforces actual orientations and necessary subadditive inequalities on $`\alpha_i`$. If the double pattern has both $`\alpha_1<3\alpha_3`$ and $`\alpha_3<3\alpha_1`$, the two odd minima are actual atoms. If $`(3\alpha_3-\alpha_1)/4\in T`$ then the third possible class-1 start is redundant and $`K_1`$ drops from three to two. This clears all remaining tests (the last 22 canonical and 15 reflected tuples occur at $`(M,v)=(8,13)`$). Both orientations are explicitly checked in [verify_quotient_four.js](verify_quotient_four.js).
