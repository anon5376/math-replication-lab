# A four-generator negative conductor bound at multiplicity at least 101

**Theorem.** If $S$ has embedding dimension four, $m\ge101$ and $W=en-c<0$, then
$$
 H=c+m-1\le m(m-2),\qquad c\le m^2-3m+1 .
$$
No assertion of Wilf for all such $m$ is made. The remaining height/conductor range has not been searched.

## 1. True occupancy and spread from a large hypothetical conductor

Assume that a counterexample has $H>m(m-2)$. The exact weighted actual head sum is $mW+m(m-1)\le m(m-2)$, since $W$ is a negative integer. Any first minimal missing word of weight at most $H$ costs $rH-(r-1)w$ from its true blocked parents, at least $H$. Thus $D$ is the complete nonnegative physical weight cap of budget $H$.

Write the three weights in nondecreasing order as $A,a_2,C$, with $\Delta=C-A$, and put $H_0=H/m$, $G=A/m$, $\Gamma=C/m$. To see the signed weighted-cap volume bound, independent rounding to the nearest lattice point changes either the positive or negative physical cost by at most half the sum of the weights. Signed points with both continuous budgets $(H-\sum_i a_i)/2$ therefore round to the signed arena injecting into the full cap. Summing volumes over orthants gives lower signed count $20[(H-\sum_i a_i)/2]^3/(6\prod_i a_i)$, since $\sum_{j=0}^3\binom{3}{j}^2=20$. Ordinary unit cubes give upper count $(H+\sum_i a_i)^3/(6\prod_i a_i)$ for the full cap. Comparing them shows $H<6.61(A+a_2+C)$: with upper ordinary radius $H+\sum a_i$ and lower signed radius $(H-\sum a_i)/2$, the required factor follows at $6.61$ from the exact integer inequality $20(561)^3>8(761)^3$. In particular
$$
 R=\lfloor H/C\rfloor\le19.
$$
Every ordinary rank through $R$ is necessarily true in this full weighted cap.

In fact $G\ge6.253$. If instead $G<6.253$, choose the minimum-generator fibres. Since $H_0>m-2\ge99$, the strict head budget makes their true mass of physical length at least $H_0/4$ greater than $1/3-8/(3H_0)>91/297$. If $\Gamma\ge16$, the continuous arithmetic remainder average on those fibre intervals is at least $6.4$ in normalized weight units: if an interval has length below $\Gamma$, its least average is half its length and the interval length is at least $H_0/4$; if its length is at least $\Gamma$, the mean is more than $.4\Gamma$. For the latter bound, write the interval length as $(q+r)\Gamma$ with $q\ge1$, $0\le r<1$, and use $(q+r^2)/(2(q+r))>.4$. The one-sided shift argument transfers to the discrete true fibre at cost at most $G/2<3.1265$. Its contribution to the actual head slack of the maximum generator would therefore exceed $(91/297)(3.2735)>1$, impossible. Hence $\Gamma<16$ in the low-$G$ branch.

Rounding down continuous nonnegative points into the full weighted cap gives its cardinality at least its unexpanded continuous volume:
$$
 m\ge\frac{H_0^3}{6\prod_i(a_i/m)}>
 \frac{(m-2)^3}{6(6.253)(16)^2}.
$$
This is false for $m\ge101$ (it fails strictly already at $101$, and $(m-2)^3/m$ increases). Thus indeed $G\ge6.253$.

Now apply the simple adjacent-pair modular bound to each generator against $\Gamma$. The true nonsingleton fibre mass exceeds $1/2-2/H_0$, and each disjoint consecutive pair averages a remainder sum of at least $\min(\gamma_i,\Gamma-\gamma_i)$. The strict head budget implies
$$
 \min(\gamma_i,\Gamma-\gamma_i)
 < \frac{3}{1/2-2/H_0}\le594/95<6.253 .
$$
Since $\gamma_i\ge G\ge6.253$, the second term is the smaller. Hence $\Delta<6.253m$. For $m\ge247$ the same calculation gives the sharper $\Delta<6.1m$.

## 2. Exact rank-cap contradiction for $m\ge247$

Let $C_s=\binom{s+3}{3}$. The complete true lower rank cap through $R$ forces
$$
 m\ge V_R=C_R+\lfloor R/2\rfloor\lceil R/2\rceil(R+1)
$$
by its signed differences with balanced budgets. This is the [signed support-binomial count](../fixed-embedding-finite-multiplicity/quadratic-height.md) for the lower cap; the strict excess over $C_R$ comes only from mixed-sign supports. In three axes, their degree-two and degree-three contributions add to $pq(R+1)$ for $p+q=R$. The formula is valid also at $R=1$.

Use $\Delta<6.1m$ and $H<(R+1)(A+\Delta)$ to infer
$$
 A> m\big((m-2)/(R+1)-6.1\big).
$$
Set $m_0=\max(247,V_R)$ and the positive integer
$$
 k=\left\lceil\frac{61(R+1)^2}{10(m_0-2)-61(R+1)}\right\rceil .
$$
Then $(R+1)\Delta<k A$, hence $H<(R+k+1)A$ and every actual rank is at most $R+k$. The exact 19 comparisons in the verifier check $C_{R+k}<m_0$ for $1\le R\le19$, contradicting $m\ge m_0$.

## 3. Exact rational shape certificate for $101\le m\le246$

Here $m\ge V_R$ implies $R\le7$, since $V_8=309$. Normalize weights by the maximum $C$, and write $u=A/C$, $v=a_2/C$, $t=H/C$. Then $0<u\le v\le1$, $R\le t<R+1$, and
$$
 (1-u)(m-2)<6.253t .
 \tag{1}
$$
This follows from $\Delta<6.253m$ and $H>m(m-2)$. Start with the seven rational boxes whose lower endpoints for $u,v$ are rounded down from $1-6.253(R+1)/(\max(101,V_R)-2)$. They cover all feasible normalized shapes.

For a sub-box, count the nonnegative cap at the coordinatewise least weights and largest budget to upper-bound $m$; count at the greatest weights and smallest budget to lower-bound $m$. These are exact integer floor sums in two cheap exponents and the final exponent's available count. Use the order $u\le v$ to tighten the box endpoints and use (1) with the resulting lower bound on $m$. For the remaining boxes count candidate signed words at the greatest weights and two budgets summing to the lower height endpoint. There are four tested splits, all explicitly enumerated in the script. Signed counts are computed by disjoint positive/negative support and ordinary floor counts on those two supports. If the signed lower count exceeds the ordinary upper bound, no actual residue injection exists in the whole box.

The exact bisection rule visits only 67 rational boxes (maximum depth six) and certifies all of them. Endpoints are represented in units of $1/32768$; all floor divisions are corrected by exact integer products, and no floating-point geometry test is used. This is a finite calculation on weighted cap **shape envelopes**, not a numerical sample of similar generator weights or a search of semigroups. It proves the remaining $101\le m\le246$ cases of the stated conditional conductor theorem.

## Exact replay

`node check_weighted_cap_small_conductors.js` checks the continuous initialization, the 19 large-multiplicity inequalities and all 67 rational shape boxes.

