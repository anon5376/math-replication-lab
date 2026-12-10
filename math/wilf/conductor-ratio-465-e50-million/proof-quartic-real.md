# Real quartic shelves and tall height

Work in the intermediate multiplicity range from [the rank reduction](proof-ranks-and-cubic.md). The [canonical quartic companion](../conductor-ratio-482-e11/proof-quartic.md) supplies the mark and literal sumset construction. The smaller numerical allowances used here are checked in the [conductor and phase inventory](proof-phases-and-coverage.md).

## 1. Actual family and mandatory slots

For each conductor group use its stated $Q_{\max}$ and the whole true squarefree quartet $F$. The canonical shadow argument gives initial omission
$$
 6Q/e+e^{-1/2}+4e^{-1/8}
$$
and the true recharge formula for $\beta=N_5/m$ once $N_4/m>1-p$:
$$
 \beta\le e^{-1/4}
 \left[\left(\frac{Q-4(1-p)}5\right)^5
 \frac{120}{24(1-p)}\right]^{1/4}.
$$
If the remaining budget is negative the quartet shadow already contradicts $\nu<Q$. Otherwise this budget is charged to the separate quintet shadow, and $m\le e^4/[24(1-p)]$. Repeating with the verified smaller $p$ also gives $m>.01e^4$. Thus the actual nonquintic omission $\alpha'$ is at most $\alpha=(6Q_{\max}+100)/e$, and $s=N_4/m=1-\alpha'-\beta\ge1-\eta$, with each group's distinct $\eta$. The family is not thinned by a mark condition.

Write $P=\partial F$, $G=\{B\in P:w_B+m<c\}$, $P_0=d|P|/N_4=4t$, and $g=d|G|/N_4$. The true low height satisfies
$$
 \nu\ge s(P_0+g)+5\beta\ge(1-\alpha)4t+sg.
$$
The real low parents, the extra translates for $G$, and the true quintic shadow are disjoint in this count. For the last inequality use $P_0\le Q/s<5$. In these proofs the spent seed is $L=\lceil\lambda n e^{-1/4}\rceil$, with its actual order statistic $T_s$. The same $\lambda$ is used in the earlier and forward bounds within each real comparison. The true lower $n\ge 4(1-\eta)m/d$ and $m>.01e^4$ imply that the at-most-two rank part occupies less than $.000030$ of the seed. Also $dL/m\le\lambda Qe^{-1/4}+d/m<4(1-\eta)\le d|P|/m$. Thus $3m\le T_s<c$ before using the seed; if $T_s\ge4m$ there are no original cheap labels.

Set $D=Q-4$, $b=D/3$, $\theta=Q-T_s/m-1$, $z=\max(b,\theta)$, and use
$$
 s_1=z,\qquad s_2=((D-z)/3)_+,\qquad s_3=((D-2z)/3)_+.
$$
For any actual accepted top $c+mu$ the four mark values are $a_B=Q-w_B/m=1+y_i-u$, where $y_i$ is the deleted primitive weight in excess of $m$, in units $m$. Their sum is $Q-3u$. A short mark is at most $1$; a tall mark is larger, and an outlying tall mark has $v=a_B-1>z$. This last parent lies strictly earlier than $T_s$. One, two and three tall marks are mandatory until the respective $s_i$, except for true no-tall all-cheap occurrences in $[b,z)$ and the actual earlier-parent events for the extra slots. Indeed the absence of tall marks below $b$ contradicts the mark sum; if $b\le u<z$ with no tall then every $y_i\le u<\theta$, hence all are cheap. With only $k=1,2$ tall and none outlying, the total mark sum is at most $4+kz$. A simultaneous second and third miss requires a single outlying tall mark with $v>2z$.

## 2. Two distinct transfers in a literal low shelf

Before $u=5-Q$ all four true parent bases lie below $4m$. At least one lies below $4m$ until $\min(1,16/3-Q)$, independent of outliers. Counting each actual base by at most $d$ extensions yields a normalized upper budget
$$
 S_4=5D-\min(D,1/3)+4\alpha+\eta+\text{mesh}
$$
for $e|S\cap[4m,c)|/m$. In the first portion a missing top cannot be quintic; the next portion pays true total omission. On the additional interval from $5-Q$ to $5-Q+s_2$, the absence of a second base below $4m$ forces an actual earlier outlier. At most one base is below $4m$, and it is that outlier. Its label has $y=v+u\ge z+5-Q$. The possible second-base loss is bounded by the true earlier count $\gamma=\lambda Qe^{-1/4}$ times the common prior probability of that event (plus omitted grid and mesh). The positive remaining part of the interval further reduces $S_4$.

For the forward transfer, keep the genuine rank-three part of the original seed. Its sum with the original cheap primitive set $A$ lies literally in $[4m,c)$. Plünnecke's inequality in the residue group gives $|4A|\le|B_3+A|^4/|B_3|^3$. The number of true all-cheap tops divided by $m$ is bounded by
$$
 \chi_4\le\min\left\{\frac{Qe^{-1/4}}{\lambda^3},
 \frac{S_4^4e^{-1/4}}{\lambda^3(1-.000030)^3\nu^3}\right\}.
$$
The no-tall loss spends only its score on $[b,z)$, with count also at most $z-b+\text{mesh}$.

For the separate earlier transfer, take the actual earlier parents with $v-z\ge x>0$. A true top at $u<x$ with no earlier parent supplies four labels in the enlarged cheap set at cutoff $T_s-xm$, whose sum with those earlier parents stays in the same literal shelf. The bounded omissions give $|4A|\ge m(x-\eta-\gamma-\text{mesh})$ for this transfer. The resulting earlier-parent tail is bounded by
$$
 \Gamma(x)\le\min\left\{\gamma,\frac{S_4^{4/3}e^{-1/3}}
 {(x-\eta-\gamma-\text{mesh})^{1/3}}\right\}
$$
when the denominator is positive, and by $\gamma$ otherwise. In particular use it at $x=z$ for a possible simultaneous loss. The forward seed and the earlier-tail parent set are different actual sets; only the literal shelf budget is common.

## 3. The same parent and the same primitive prior

Under the actual uniform primitive prior consider a label set of lower excess $a$ and, when known, width at most $w$. If its prior mass is $p$, the probability that at least $k$ of four independent draws are in it is binomial. Actual accepted offsets for that event satisfy $u\ge ka-D$; for $k=4$ their possible interval also has length at most $4w$. Intersect with the unit interval, pay the mesh, and divide by $s\ge1-\eta$ to upper bound the **conditional accepted-grid mass** by $U$. The actual binomial probability is then at most $1-\rho+\rho U$. The same prior is used for the early upper caps and the unused-capacity term below.

Use the nonnegative score $f(u)=1+\cos(2\pi(u-\kappa))$ with a rational center $\kappa$. For each genuine tall parent $B$ its ambient extensions contribute at most $1+|\mu_2|$ on average. In that same parent's raw capacity, labels with $y<v$ cannot reach any actual top: for them $u=y-v<0$. Their weighted contribution is at least the true prior mass lower bound times $\inf_{[-v,0]}f$. Subtract this unused capacity at that very parent before charging it for missing slots. This is a signed bound; replacing a negative total by zero is permitted when taking an upper bound, but no unused contribution of another parent is charged.

For a missing second slot the three retained labels are all short; hence each $y_i\le u<s_2$. Since their sum is $D-v$, the actual completing label lies in
$$
 J_2(v)=[(D+2v)/3, v+s_2].
$$
For a missing third with two tall axes charge the largest tall axis, which is outlying. If $M$ is the maximum retained excess then two retained axes are short, so $D-v-M\le2u$ and $M\le v+u$. Thus $y\ge(D+v)/3$; the larger of the two tall axes also satisfies $y\ge(D+z)/3$. If only one is tall the first bound is stronger. Separate parents with $M>s_{2,\max}$, which cannot pay the missing second slot. For the other class, at most one retained axis is not short and it is at most $s_{2,\max}$, so the third-slot charge also has $y\ge D-s_{2,\max}-s_{3,\max}$. In both classes the third-slot window ends at $v+s_3$. Only a true deep parent $v>2z$ can pay a second unit for the same extension. The comparisons either use the full three-slot lower tally with these actual bounds, or use a two-slot lower tally by dropping the third compulsory integral.

There is a joint literal shelf comparison. The outlier that is uniquely below $4m$ in a second-base failure at $u\in[5-Q,5-Q+s_2)$ has all retained excesses $y_i\le u-(5-Q)$, since the three other bases are not below $4m$. Its completing label lies in $J_2(v)+(5-Q)$. These later labels are disjoint from the early ones. If $p$ and $q$ are the two respective prior masses for the same parent, the event that all four independent labels are in their union has probability $(p+q)^4$. The accepted offset belongs to one of the five real interval sums (four choices from those two intervals less $D$). Bound their common accepted-grid union, and use the same rejection allowance once. For the analogous three-window comparison, include the legal third-slot interval when the retained maximum permits it; the union of the early windows is treated as a single prior event except for the true possible second unit at $v>2z$. All four draws can then occupy one of at most fifteen real interval sums.

The normalized shelf available to the first no-tall count is at most a fixed baseline plus the actual total later-window deficit. Since $S\mapsto C S^4$ is increasing with derivative at most $4CS_0^3$ on $[0,S_0]$, this forward increase is bounded by a nonnegative linear cost per later deficit. It can be combined with the same parent's early costs, prior union cap, and unused-capacity credit. The certificates take the better of whole valid tally estimates, not incompatible partial minima.

For the final conductor group there is also a true earlier-parent layer cake. On an $x$-early top the extension of any earlier parent has real cost in $[v,v+x]$. If $z>b$, then $z=\theta$ and an earlier parent has $v\ge z$. Thus the earlier exclusion needed for the tail construction can pay $\gamma$ times the prior interval cap for lower end $z$ and width $x$, rather than all $\gamma$. On a box that can touch $z=b$ use the original count. For successive actual $v$ bins replace upper costs by their nondecreasing running maxima $M_i$. If $v_i$ are their lower endpoints, the total cost is at most
$$
 \gamma M_0+\sum_{i\ge1}(M_i-M_{i-1})\Gamma((v_i-z_{\max})_+).
$$
This uses the one underlying true earlier-parent set.

## 4. The literally smaller first-slot shelf in the final strip

In a true first-slot no-tall failure with $u<w\le z$, each $y_i\le u$ and their sum is $D+u$. Necessarily every $y_i\ge D-2u\ge D-2w$. The cheap set may be filtered at $a=(D_{\min}-2w)_+$ without losing any such top. Then its sums with the same true rank-three forward seed lie literally in $[(4+a)m,c)$.

For cutoff $4+a$ all four true bases are below it until $b_a=5-Q+a$. At least one is below it until $\ell_a=16/3-Q+4a/3$ by the mark sum. A second is required on $[b_a,b_a+s_2)$ except when one earlier outlier is the unique base below the cutoff. Its true completing label has $y\ge z+b_a$. Consequently the upper budget for this shifted shelf uses the lower count $3b_a+\ell_a$, less four true omitted-grid terms and mesh, and the positive additional second incidence after its own true earlier and omitted losses. All endpoints and their order are checked outward in each active box. Its forward fourth-power coefficient uses the original rank-three seed size and the independently established absolute $\nu$ bound.

An independent early cap uses the true rank-three parents below $T_s+xm$ for $x>0$. Each actual top $u<x$ that is not all-cheap supplies one such parent by deleting a noncheap axis. An earlier parent is eligible too, so the anchor counts at least $m(x-\epsilon_{\rm grid}-\chi_4-\text{mesh})/d$ distinct parents, with **no earlier-parent deduction**. Use $\epsilon_{\rm grid}=\alpha$ if $x\le5-Q_{\max}$, and $\eta$ otherwise. Here $\chi_4$ is the bound for all original cheap tops, not a bound restricted to no-tall tops. For the first failures at $u<z-x$, the four labels are cheap at cutoff $T_s+xm$, still obeying their same lower cutoff $a$. The anchor sumset stays in the same smaller literal shelf. Thus the early failure fraction is bounded by the fourth power of that shelf budget divided by $e(x-\epsilon_{\rm grid}-\chi_4-\text{mesh})^3$ when that denominator is positive. Take the better of this, the original-filtered forward bound, and the actual interval width. The first-slot weighted loss is bounded by the cumulative failure bounds at rational cuts, using successive nonnegative score differences on a decreasing score interval. Otherwise use the safe supremum bound.

## 5. Matching height with the actual density

After scored mandatory tall slots and the indicated losses the verified lower score $H$ obeys
$$
 H\le (1+|\mu_2|)sg
 \le (1+|\mu_2|)(\nu-4(1-\alpha)t).
$$
Pay at most $6\alpha$ for nonquintic omitted rows across three slots of score at most two. Only the first slot can meet quintic offsets in these charts; any such omitted score is at most $2\eta$. Mesh is separate. Weighted comparisons use the actual signed capacity deductions and the actual above-shelf loss estimates.

By the genuine even moment equation $|\mu_2|$ is bounded by the positive root $x$ of
$$
 x^4=\rho(t-1)+(1-\rho t)x+\varepsilon .
$$
Here $\varepsilon$ is the verified projected error, and the root interval and $4x^3-1+\rho t>0$ are checked. For fixed density the real height upper $(Q_h-4(1-\alpha)t)(1+x)$ decreases with $t$ on the tested domain: differentiate using $x_t=\rho(1-x)/(4x^3-1+\rho t)$ and the checked budget bounds. After the independent phase threshold $T$, the lower $t$ for real comparisons is $\max(T,G_4\rho^{-1/4})$. On the shadow branch the resulting height upper increases with $\rho$; on the constant-$T$ branch it decreases. The sign checks use $x_\rho=((t-1)-tx)/(4x^3-1+\rho t)$ on the constant branch and $x'=((3/4)t(1-x)-1)/(4x^3-1+\rho t)$ on the shadow branch. On each density band this bounds the true height by the value nearest $(G_4/T)^4$, using the band itself also for the actual occupancy quotas. Absolute $\nu$ tests use the same reasoning with a proposed upper $\nu_*$ in place of $Q_h$. Their forward shelves use **only the prior weaker** $\nu$ lower; the final real comparisons then use the independently established stronger value.

[The coverage chapter](proof-phases-and-coverage.md) identifies the exact inequalities, independent phase premises, and closed conductor groups.
