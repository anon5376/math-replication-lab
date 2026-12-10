# 2. Finite cubic obstruction

Take the unchanged cubic squarefree top family with
$N\ge(1-\eta)m$ from [Step 1](01-apery-rank.md), necessarily
$m>e^3/40$. Put $\rho=6m/e^3$, $k=3\rho^{-1/3}$, $s=Q-k$,
and let $t$ be the seed of Step 1. Denote the normalized actual tall
parent count by $h$. The true low-translate and first-shadow
bounds give $h\le s+6\eta$. The good tops, for which all parents weigh
at least $tm$ and some axis weighs at least $(Q-t-\ell)m$, miss
at most $2\eta m$ sites. The prime fractions are taken over all $d$
actual nonmultiplicity generators, not conditioned on a good top.
Use $\ell=10^{-10}$, $\eta=10^{-24}$, $\delta=10^{-9}$,
$\epsilon=10^{-7}$, and $\zeta_c=10^{-6}$.

In the clipped branch write $j=3$ for the fixed rank.
For both un-clipped branches, writing $v=(t-2)/2$ and $b=(Q-3)/2$,
the individual lower bound $a_i/m\ge2t-Q-u$ follows by adding its
two actual sibling parent bounds and subtracting the top weight.
The lower endpoint $v>0$ follows from $t>2$.

## 1. Density cap from the unconditioned cubic phase

 For r=3, with untouched crowding N≥(1−eta)m and m>e^3/40, write R=.914. Independent ordered axes hit F with probability tau=6N/d^3; condition on the hit. If rho≥R, thin independently to exact mass R(1−eta). The accepted weight law is unchanged and differs in its first four centered harmonic moments from the continuous unit semicircle by at most gamma=2eta+16/m<3eta (remove missing grid sites and use a width-1/m coupling). For the one-axis moments s_j and U_j=(2/pi,0,−2/(3pi),0)_j, the positive residual gives |s_j^3−R U_j|≤1−R+5eta<B=1−R+10^-7. With A=2R/pi, the odd disks have centers on their cubic-root branches, moduli <.835 and <.579; their radii are outer minus inner moduli, with inner moduli >.7915 and >.47615. This follows by expanding (1+z)^(1/3) on |z|≤B/a<1 for radicand a=A or A/3: the sum of absolute nonconstant Taylor coefficients at B/a is 1−(1−B/a)^(1/3). Both even moduli are <.44141. Rotate the first branch to positive real and conjugate if necessary so the third branch center is at π/3 or π. In the first case use P shifted by π/12 and cos(π/12)>.96592; in the second use unshifted T. The exact upper bounds are −7.00949912 and −6.05139, each below its pointwise floor. The two polynomials are P(t)=−12cos(t)+8cos(2t)−4cos(3t)+cos(4t) and T(t)=−7cos(t)+2cos(3t)−cos(4t). If x=cos(t), P=8x²(x−1)²−7 and T+6=(1−x)(8x³−8x+5), nonnegative on |x|≤1 because min(x³−x)=−2/(3sqrt(3)). The same pointwise floors are used in the quintic Fourier proof. The finite cubic contradiction shows rho<R, whence k=3 rho^(−1/3)>3.091. Run `numeric/04-unconditioned-cubic-phase.py` for the exact arithmetic. The same two elementary trigonometric floors are used in [the quintic phase](01-apery-rank.md#rank-six-and-rank-five).

## 2. A clipped high-axis prefix

Let $\theta=Q-t-1$ and define high as normalized excess over one at least $\theta-\ell$; let $p$ be the high-axis fraction. If $\theta\ge1$, every good top before $1-\ell$ has a tall high, and every high axis in any selected top before that cutoff is tall. Thus $sp\ge1-\epsilon$. Actual ordered acceptance has probability $\tau=j!N/d^j$, $|\tau-\rho|<2\eta$. Counting ambient high occurrences, then converting to $\rho$ times top-normalized incidences, costs at most $j^2/e$ for $(d/e)^j$. The omitted last $\ell$-strip costs at most $j(\ell+2/m)$ in top units; replacing $h$ by $s$ costs $6\eta$. These losses, including the acceptance discrepancy, are within $\epsilon$ for the argument below.

*Cubic clip.* The discarded high count has the **sharper** upper bound $2(1-\tau)+p^3$, since any rejected triple without three high axes removes at most two high occurrences. Hence $\rho sp\ge3p-2(1-\rho)-p^3-\epsilon$. Furthermore a top using three high axes costs $\ge6-3\ell$. At least a fraction $\min(1,6-Q-3\ell)-\eta-2/m>.599$ of the full grid is actually selected below that threshold; all such triples have a low axis. Ambient non-all-high probability $1-p^3$ is therefore at least $.599\rho$ (the factor $(e/d)^3\ge1$ can be discarded). We need simultaneously
$
 sp\ge1-\epsilon,\quad p^3\le1-.599\rho,\quad
 (3-\rho s)p-p^3-2(1-\rho)\le\epsilon .
$
Now $k\in[3,4.401]$ by $s\ge1-\epsilon$, $\rho=(3/k)^3$. On each closed $k$-bin $[a,b]$ of width at most $1/200$, set $S=5.4-a,\ U_\rho=(3/a)^3,\ L_\rho=(3/b)^3$. The allowed $p$-interval relaxes to $[(1-\epsilon)/S,(1-.599L_\rho)^{1/3}]$; round its upper endpoint upward by a certified rational cube bracket. The last left expression is at least the concave polynomial $(3-U_\rho S)p-p^3-2(1-L_\rho)$; it is enough to check its minimum at the two relaxed endpoints. Empty bins are discarded. `numeric/05-clipped-cubic.py` checks every bin and lower bound $>.02$, contradicting the final inequality. This deals with all clipped cubic cases through 5.4, including $Q=5$, without a limiting endpoint assumption.

## 3. Cubic with $\theta<1$ up to $Q=5$

Put $b=(Q-3)/2,\ v=(t-2)/2$. The first tall deletion is compulsory up to $\max(b,\theta)$ except the seed loss $\ell$, a second up to $v$, and a third up to $2v-b$ when positive (each axis weighs $\ge2t-Q-u$). Since $\theta=Q-3-2v$, the first two strips require $s+6\eta\ge3(Q-3)/4-\delta$. Counting the first strip through $b$ and the stricter strips gives $h\ge3v-\delta$, hence $\theta\ge z_c-\epsilon$, $z_c=Q-3-2s/3$. We have $2\epsilon<z_c<1+\epsilon$ (use $k>3.091$ and the first strip bound). Thus $[0,z_c-2\epsilon)$ really fits the finite grid. A baseline tall high is present throughout $[0,b)$; all high axes are tall throughout $[0,z_c-2\epsilon)$. Count extras only beyond the first, so if the second range exceeds $b$ there is no double charge. Capacities for exactly one, and exactly one-or-two high, are $3p(1-p)^2/\rho$ and $3p(1-p)/\rho$. Therefore
$
 sp\ge b-\epsilon,\qquad
 (p+2j/3)s+\frac3\rho p(1-p)(j-p)-\frac{2j+1}{2}(Q-3)
 \ge-10\epsilon,\quad j=1,2 .
$
All errors are smaller than the displayed slack: at most three mesh/exception losses $2\eta+2/m$, two shortened excess intervals $2\epsilon$ each and $6\eta$ from $h$. Use $p>.52,\ \rho^{2/3}>.35$, from $s<Q-3.091$ and the first shadow. The left sides increase in $\rho$ on $p\ge.52$ for $j=1$ and $p\ge.86$ for $j=2$: their derivatives multiplied by $\rho^2$ are $(p+2j/3)\rho^{2/3}-3p(1-p)(j-p)$. For the first, the term $p(1-p)^2$ decreases when $p\ge.52$, so the uniform upper uses $p=.52$; for the second bound by $(1-.86)(2-.86)$. Then increase $\rho$ to .914 and $s$ to $Q-3.091$. Its $Q$-slope is $p-5/6$ or $p-7/6$. Use $j=1,Q=4$ for $p\le5/6$ (tangent at .52 up to $2/3$, convexity thereafter), $j=1,Q=5$ for $p\in[5/6,.86]$ (convex), and $j=2,Q=4$ thereafter (decreasing). All exact relaxed uppers in `numeric/03-carry-and-cubic-lower.py` are $<-.02<-10\epsilon$. This proves the finite cubic bridge through exactly five.

## 4. Cubic with $\theta<1$ from $Q=5$ to $5.4$: linked upper-axis proof

Here $b=(Q-3)/2\ge1$, so one tall is compulsory on the entire top grid. Keep $v=(t-2)/2$, with $(Q-4)/2<v\le(Q-3)/3<1$. Define upper axes as normalized excess at least $v-\ell$, their fraction $p_U$. We have $p\le p_U$ since $\theta\ge v$. Every good top has a high axis and at least two upper axes (two nonupper axes would have a pair cost $<2+2v$). There is a tall high at every good offset: before $\theta-\ell$ from the seed, afterward any tall axis is high. Likewise every good offset has a tall upper, and before $v-\ell$ all upper axes in the top are tall. There are at least two tall before $v$ and three before $2v-b$ if positive, by the same pair-cost bound as above.

Define
$
 C_H=\frac{3p(1-p)^2}{\rho},\quad C_{12}=\frac{3p(1-p)}{\rho},\quad
 C_U=\frac{3p_U^2(1-p_U)}{\rho},\quad C_J=\frac{6p(p_U-p)(1-p_U)}{\rho}.
$
These are the ambient capacities in units of $m$, with $d^3\le e^3$, not assumptions on the selected distribution. With conservative common error $\zeta_c=10^{-6}$ the necessary inequalities are
$
\begin{split}
&s\ge1+v+(2v-b)_+-\zeta_c,\qquad sp\ge1-\zeta_c,\\
&sp+C_H\ge1+\theta-\zeta_c,\qquad sp+C_H+C_{12}\ge 1+2\theta-\zeta_c,\\
&sp_U\ge1+v-\zeta_c,\qquad sp_U+C_U\ge1+2v-\zeta_c,\\
&s(p+p_U)+C_J\ge2+2v-\zeta_c .
\end{split}
$
The high extras count the second and third high during $[0,\theta-\ell)$; upper extras count a third upper during $[0,v-\ell)$. For the joint inequality, both the baseline high and baseline upper are counted, with another compulsory upper during $[0,v-\ell)$. Every early good top exceeds this three-membership baseline except the type H, upper-but-not-H, outside-upper. Because all upper axes are tall there, this type has capacity $C_J$. A high tall incidence counts on both sides as a high and an upper membership. Losses per inequality are bounded by $10\ell+20\eta+30/m<\zeta_c$, including $h\le s+6\eta$; in particular no ideal full-prefix count is inserted without error. The actual ordered good-top mass is also at least $(1-2\eta)\rho$; it lies inside the at-least-one-high, at-least-two-upper event of probability
$
 1-(1-p)^3-3p(1-p_U)^2 .
$

**Exact cover after eliminating $v$.** From $s\ge1+v-\zeta_c$ and $v>(Q-4)/2$, $k<3.701$; also $k>3.091,\ p>.43,\ p_U>.64$, using $s\le5.4-3.091$ in the baselines. On each closed box $[q_l,q_h]\times[k_l,k_h]\times[p_l,p_h]\times[u_l,u_h]$ in the resulting four-variable domain, enforce $p\le p_U$ by truncating upper/lower endpoints or discarding. Let $S=q_h-k_l$, $J=(k_h/3)^3$, an upper bound on $s$ and $1/\rho$, respectively. Bound $C_H$ and $C_H+C_{12}$ by evaluating their decreasing $p$-factors at $p_l$ ($p\ge.43$); bound $C_U$ at the clamp of $2/3$ to the upper-fraction interval. For $C_J$ take the smaller of the elementary product bound and $6Jp_l(1-p_l)^2/4$, since $(p_U-p)(1-p_U)\le(1-p)^2/4$. First reject by the high baseline or by the ambient type-and-density support inequality if possible. For all remaining boxes the formulas above give the interval bounds from the high inequalities on the lower end of $v$, and the uncolored and upper/joint inequalities on its upper end. `numeric/06-linked-cubic.py` computes those one-sided rational bounds, covering every box by bisection until the v-interval is empty or the earlier checks reject. All 731 visited boxes close, maximum depth 12, without semigroup enumeration or tolerance. This rules out the entire $Q\ge5,\theta<1$ cubic strip.


The two unclipped cases overlap at $Q=5$. In the lower one the first baseline ends at $b=1$ on the actual grid $u<1$. No new top at $u=1$ is introduced. The exact finite seed envelope is $Qe^{-1/4}+e/m\le Q/10^{37}+40/10^{300}<\ell-2\eta$, sufficient also for cubic rank, and $L_0/e>(2/40)e^{2/3}\ge(2/40)10^{100}$. The lower comparisons, including $z_c>2\epsilon$ at $Q=4.7$, are checked in `numeric/03-carry-and-cubic-lower.py`.
