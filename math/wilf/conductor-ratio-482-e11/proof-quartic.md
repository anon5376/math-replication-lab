# Quartic marks, literal shelves, and score bounds

Use the whole actual squarefree quartic family from [the rank chapter](proof-rank.md). Put $P=\partial F$, $G=\{B\in P:w_B+m<c\}$, $P_0=d|P|/N=4t$, $g=d|G|/N$, and $s=N/m$. A member of $G$ is called tall. The actual low budget is
$$
 \nu=\frac{en}{m}\ \ge\ s(P_0+g)+5\beta,\qquad \beta=N_5/m .
\tag{1}
$$
Indeed the distinct low bases in $P$, their distinct additional translates when tall, and the actual rank-four parents of the degree-five tops are disjoint. This bound charges an omitted quintic top a real low shadow cost, rather than adding only a uniform omitted-grid error.

## 1. The quartic seed and its true mandatory intervals

One first obtains $\rho<.95$. Otherwise thin the actual accepted term to mass .95 in $\mu^{*4}$. The .00057 Fourier radius and the first and second semicircle moments force $|\mu_2|<.475$ and $|\mu_1|^2>(1+.475)/2$, contradicting $|\mu_2-\mu_1^2|\le1-|\mu_1|^2$. By (1) and the stronger shadow factor, this gives $\nu>4.06$; in particular $Q\le4$ is impossible in this rank. See [02](certificates/02-canonical-rank-constants.py).

The real seed is the $L$-th Apéry value $T_s$, for $L=\lceil(4/3)n e^{-1/4}\rceil$. From $\rho>.76$ we have $n\ge4N/d> e^3/8$. The weaker preliminary first-shadow and unweighted estimate below can also establish $\rho>.76$ after taking this seed: before that estimate, the reloaded quartet concentration and $m>e^4/100$ already give $n\ge4N/d$ and $L>e(e+1)/2$, so the definition of the seed has no dependence on that density conclusion. It follows that $3m\le T_s<c$.

Put $D=Q-4$, $b=D/3$, $\theta=Q-T_s/m-1$, $z=\max(b,\theta)$. Then $b\le z\le D$; in the lower quartic case $z>.02$, and on the upper conductor strip $z\ge.25$. For an actual top word $c+mu$ and each deleted parent define its mark $a_B=Q-w_B/m=1+y_i-u$. We have $\sum a_B=Q-3u$. A short mark has $a_B\le1$, an ordinary tall mark has $1<a_B\le1+z$, and an outlying tall mark has $a_B>1+z$. An outlying mark has a true earlier parent $w_B<T_s$. The selected family still includes these words; it is not conditioned on the seed.

The ideal mandatory tall counts are one on each of the three intervals with lengths
$$
 s_1=z,\qquad s_2=((D-z)/3)_+,\qquad s_3=((D-2z)/3)_+ .
\tag{2}
$$
For the baseline $u<b$, no tall would imply $\sum a_B\le4$, which is impossible. If $b\le u<z$ and there is no tall, then all $y_i\le u<\theta$, so the word is all-cheap at $T_s$. For an extra slot, if all tall marks are ordinary and only $k=1,2$ are tall, then $\sum a_B\le4+kz$; this proves the stated endpoints unless some actual tall mark is outlying. No fourth slot is required by this inequality because $3z\ge D$.

The two exceptional event sizes initially satisfy
$$
 \gamma=\frac{d(L-1)}m\le (4/3)Qe^{-1/4},\qquad
 \chi\le Q(4/3)^{-3}e^{-1/4}.
\tag{3}
$$
The first bounds words extending an earlier parent. For the second, let $A(v)$ denote the primitive residue set of literal weight $<c-mv$, and $B(v)$ the Apéry residue ball of weight $\le mv$. The set $B(v)+A(v)$ has representatives below $c$. For $A=A(T_s/m)$, Plünnecke–Petridis gives $|4A|\le |B+A|^4/|B|^3\le n^4/L^3$. An actual all-cheap top is a distinct residue in $4A$. The two bounds are used for their own events.

## 2. A real low shelf and the two separate sumset transfers

Fix a closed chart $Q\in[Q_l,Q_h]$, $z\in[z_l,z_h]$. A parent base is below $4m$ exactly when $a_B>Q-4$. All four are below $4m$ for $u<5-Q$. With no outlying mark, if at most $j$ bases are below $4m$, then
$$
 Q-3u\le(4-j)(Q-4)+j(1+z) \qquad (0\le j\le3).
$$
The $j=0$ implication requires no exclusion of outliers. At every real point of the chart use the lower endpoints
$$
 b_4=5-Q_h,\quad
 l_j=((j-3)Q_h+16-5j-jz_h)/3,\quad 0\le j\le3.
$$
Count the required $j+1$-st actual low bases on $[0,\max(b_4,l_j))$, allowing the actual earlier-parent exception only when $j\ge1$ and $l_j>b_4$. Since an actual canonical base extends by at most $d$ labels, distinct bases are counted by a single incidence inequality. Grid rounding and omitted top words lose at most $20/m+4\eta$. Hence in units $e/m$ the number of low elements strictly below $4m$ is at least
$$
 L_4=\sum_{j=0}^3\max(b_4,l_j)-4\eta-\gamma\sum_{j=1}^3{\bf1}_{l_j>b_4}-20/m .
$$
In particular $S_4=Q_h-L_4$ is an upper bound for $e|S\cap[4m,c)|/m$ under the failure assumption. We use this bound only for literal sums in that interval.

**Earlier-parent overhang.** For $x>0$ take the genuine rank-three parents with $p_B=(a_B-1-z)_+\ge x$. Their base weights are at most $T_s-xm$. With $A=A(T_s/m-x)$, every sum of such a parent and a generator in $A$ lies literally in $[4m,c)$. On the other hand, among actual quartic tops at $u<x$ there are at least $m(x-\alpha_-)$ with no earlier parent, for $\alpha_-=\eta+\gamma+1/m$. All four generators of any such top belong to this same $A$, because their deleted parents have weight at least $T_s$. Thus $|4A|\ge m(x-\alpha_-)$. When $x>\alpha_-$ and the earlier parent set is nonempty, Plünnecke–Petridis yields
$$
 \frac d m|\{B:p_B\ge x\}|
 \le \min\!\left\{\gamma,\frac{S_4^{4/3}e^{-1/3}}{(x-\alpha_-)^{1/3}}\right\}.
\tag{4}
$$
For the initial portion use just $\gamma$. When only the unrefined pre-shelf budget is needed, use $Q$ in place of $S_4$. A parent with $a_B>1+2z$ has $p_B>z$, giving the separate deeper-parent bound.

**Forward cheap shell.** Keep the same $L,T_s$. If $T_s\ge4m$, $A(T_s/m)$ is empty. Otherwise all elements of $B(T_s/m)$ have canonical degree at most three. Remove at most $e(e+1)/2$ rank-at-most-two elements. The remainder $B_3$ has rank three and cardinality at least $(1-\varepsilon)L$, $\varepsilon=2\cdot10^{-8}$. This follows from $n>e^3/8$, $L\ge(4/3)ne^{-1/4}$, and a direct fourth-power comparison at $e=10^{11}$. Its sums with the original cheap $A$ lie literally in $[4m,c)$. Hence the actual all-cheap top fraction is at most
$$
 \chi_4=\min\left\{\chi,\frac{S_4^4e^{-1/4}}{(4/3)^3(1-\varepsilon)^3\nu^3}\right\}.
\tag{5}
$$
This uses $\nu>4.06$ for the first scalar application and $\nu>4.69$ only after the independent proof given below.

For the late tail take $x>\alpha_+=\eta+\gamma+\chi_4+1/m$. The actual quartic tops at $u<x$, excluding earlier and all-cheap, give at least $m(x-\alpha_+)/d$ distinct genuine rank-three parents below $T_s+xm$: for each such top delete a noncheap axis. An actual no-tall first-slot failure at $u<z-x$ can occur only if $z=\theta>b$, and all its generators lie in $A(T_s/m+x)$. The sumset of the just constructed parents and these cheap generators stays in $[4m,c)$. The true fraction of these late failures is therefore at most
$$
 \min\{\chi_4,S_4^4/[e(x-\alpha_+)^3]\}.
$$
Integrating the minimum gives the distance-weighted cap
$\chi_4\alpha_++\tfrac32(S_4^4\chi_4^2/e)^{1/3}$.
The constructions for (4) and (5) involve different actual parent sets. Neither conclusion claims cancellation between the two exceptional classes.

## 3. Finite tally, true label capacity, and the scalar heights

A missed second slot at $u<s_2$ has just one tall axis, and its deleting label has
$y\ge D-2u>D/3+2z/3$. A missed third slot with two tall axes at $u<s_3$ has a largest tall axis with $y\ge(D-u)/2>D/3+z/3$; that axis is outlying. If both extra slots are missed, the one tall axis has $a_B>1+2z$ and $y>D/3+4z/3$. Pay a single first outlier, plus the separate deeper class for the additional miss. In the primary charge a rank-three parent whose own largest axis exceeds $s_{2,\max}$ cannot pay for the second slot. If its largest axis is at most $s_{2,\max}$, then the type-three deletion, with one other tall and two short members of the parent, needs $y\ge D_{\min}-s_{2,\max}-s_{3,\max}$. The two parent classes are disjoint, so their common total capacity is bounded by the larger, not the sum, of their corresponding normalized primitive capacity bounds.

For clarity, a label quota here is a bound under the true uniform primitive law. If $f(y)\ge0$ is a threshold cost function with supremum $M$ and the genuine accepted density is at least $R$, exchangeability gives
$$
 \mathbb E_{\rm primitive} f(y)
 \le (1-R)M+\frac{R}{4(1-\eta)}
       \left[\int_0^1
       \max_{\substack{y_i\ge0\\\sum y_i\le D+u}}\sum_{i=1}^4 f(y_i)\,du
          +\mathrm{mesh}\right] .
\tag{6}
$$
One may also cap the accepted term by $RM$. The maximization for the step costs in the certificate is a finite integer occupancy problem: give each qualifying label its appropriate least cost, use at most four labels, and test the total against the actual real $D+u$. The endpoint function is monotone, so this replaces the actual accepted offsets by the full uniform grid with a one-sided mesh error and divides by $s\ge1-\eta$. This uses the same actual acceptance law for all thresholds.

Use the nonnegative score $1+\Re(\bar\xi e^{2\pi i(u-1/2)})$, $|\xi|\le1$. Summing this over actual tall deletions gives a lower bound from (2), with the finite losses for the no-tall, V1, and deeper cases from (3)–(6). Its ambient sum over all extensions of an actual tall parent is at most $1+D_2$ per extension, where $D_2=|\mu_2|$. Use units $m$: the actual normalized tall convolution mass is $s g$. In each $z$-cell the phase center $\xi$ is a single rational norm-bounded direction chosen from the ideal integrals at the center of that cell; no independent maximizers on different intervals are used in its first-order lower bound.

The rank-five omission happens only at $u\ge5-Q$. Its compulsory slot bound in this window is charged on that support, and one can credit .70 per omitted quintic in the centered lower score. Let $H_{\rm net}$ denote the resulting scored lower after all payments, so $H_{\rm net}\le sg(1+D_2)+.70\beta$. Since $P_0<5-.70$ on the actual tests and $P_0\alpha<\mathrm{HTEPS}=6.3\cdot10^{-9}$, (1) gives
$$
 H_{\rm net}\le(\nu-P_0+\mathrm{HTEPS})(1+D_2)
 <(Q-P_0+\mathrm{HTEPS})(1+D_2).
\tag{7}
$$
The .00057 Fourier error and this absolute height remainder are not interchangeable. The same argument with score 1 gives the unweighted tally $I=\sum s_i\ge2b$, and $I=b+2z/3$ when $z\ge3b/2$. Initially the unweighted errors are .01864 on the upper ratio strip and .0245 on the lower ratio join. The preliminary bounds are obtained directly from (3), the deeper estimate in (4) with $Q$ in place of $S_4$, and the true rank omissions: at most two omitted compulsory slots for a quintic on the upper strip and at most one on the lower join. These give
$t\le(Q+8)/12+(\mathrm{IEPS}+\mathrm{HTEPS})/4$
and $\rho>.76$ by the shadow factor. Thus no sharpened shelf input is needed to get this first density floor.

At a t ceiling $T$, the projected even bound from the true rejected-prefix laws gives $D_2$ at most the positive root of
$$
 x^4-\rho(T-1)-(1-\rho T)x-\mathrm{FEPS}=0.
\tag{8}
$$
The real height checks use (7) at the same density as (8). For the noniterated bounds at $t\ge G_4\rho^{-1/4}$, the actual right side of (7) with the even root as a function of t is decreasing in t. This follows by implicit differentiation and the checked enclosing root interval, since
$\partial_tD_2=\rho(1-D_2)/(4D_2^3-1+\rho t)$.
The fixed-center score changes by at most $4/3$ per unit of Q: only the last two intervals in (2) lengthen, each by $1/3$ and with integrand bounded by two. The right side of (7) has the larger Q-slope $1+D_2$ in these tests. All comparisons at a numerical upper endpoint of Q use this slope.

This yields the lower-conductor quartic splice: the wide-coarse gate [03](certificates/03-wide-coarse-density.py) gives $\rho<.879$, [04](certificates/04-lower-quartic-height.py) gives $\rho>.832$ and then $\rho>.835,\ t<1.05020$ on the subbands $[4.06,4.72]$ and $[4.72,4.75]$. The [coarse](certificates/05-lower-coarse-phase.py) and [fine](certificates/06-lower-fine-phase.py) positive-law checks then rule this out, as explained in [the phase chapter](proof-phases.md).

For the upper conductor strip [11](certificates/11-upper-scalar-and-z.py) uses the true profile and the wide-coarse gate to get $.8<\rho<.879,\ t<1.061$. On $z\ge.50$ a second missed extra is impossible and the first-charge label has $y\ge7/12$, by (6). With the absolute rank-five debit the unweighted bound gives $z<.6137$.

Finally, the sharper numerator budget needed for (5) is proved independently without (5). From (7),
$\nu\ge P_0+H_{\rm net}/(1+D_2)-\mathrm{HTEPS}$.
With the original non-shelf H on $[4.75,4.77]$, $[4.77,4.8]$, and $[4.8,4.82]$, apply the fixed-center slope and retain the same density for the lower $G_4 4\rho^{-1/4}$ and the upper root. [13](certificates/13-absolute-nu.py) gives respective lower budgets $4.70253691,4.71125688,4.73115087$, all above 4.69. A fixed $Q=4.82$ score bound is not being used as a uniform literal-Q bound.

## 4. From one marked score to a contradiction on a chart

A chart specifies trigonometric polynomials $A,B,T,H_i$ using modes zero, one and three and literal hinge cuts $c_i$. In one common phase convention the score is
$$
 S(a,Y)=A(Y)+aB(Y)+{\bf1}_{a>1}T(Y)+\sum_i(a-c_i)_+H_i(Y).
\tag{9}
$$
The actual output phase $Y$ is the product phase of the parent and additional primitive. The numerical row uses reciprocal coefficients in modes one and three: division by the actual $\mu_l$ makes independent extension cancel that factor exactly in the ambient expectation. The phase certificates provide nonzero harmonics and an outer polygon of the allowed reciprocal values. On a chart the polynomials providing the mandatory slots and hinges are checked nonnegative where their lower bounds are used. The whole shifted score is nonnegative on ordinary short and tall parent marks.

Sum (9) over real deletions of an accepted word. Since $\sum a=Q-3u$, the affine sum is exact. Each nonnegative hinge component contributes at least $(Q-3u-4c_i)_+H_i(Y)$ by convexity; the lower tally (2) is used with its finite expenses from (4)–(6). The ambient upper is obtained by summing the same score over every genuine parent and all independent primitive labels, not by inventing low representative scores. Each actual accepted deletion is an actual pair in this ambient sum.

In ordinary charts the two ambient maxima are bounded by a short cap $M_s$ and a tall cap $M_t$, with $M_s\ge1$ and $M_t\ge M_s$. By (1) their joint budget is at most
$M_s(Q-5\beta)+(M_t-M_s)(Q-5\beta-sP_0)$.
Whenever a lower $P_0$ is used, the missing nonquintic and quintic height components are accounted for in their original m units. The quintic credit for this bound is at least five per omitted quintic; its lower-score loss is only charged for the actual window $u\ge5-Q$, with the same m normalization. The common-cap rows are the corresponding direct specialization of this low budget.

For an outlying mark $a>1+z$, use the nonnegative continuation $\max(0,S)$, keeping $a$ literal. There are two distinct costs. For the expected *unclipped* score, all cuts are active and the untransformed coefficients have the form $C+aD$. Its actual parent phase in units of $\pi$ is $Q/4-3/8-a$. Differentiate the same function with the same $a$ in both places:
$$
 \frac{d}{da}\operatorname{ev}(C+aD,Q/4-3/8-a)
 =\operatorname{ev}\big(D+\mathcal L(C+aD),\,Q/4-3/8-a\big),
$$
where $\mathcal L$ multiplies harmonic $l$ by $-il\pi$. Integrate each exact interval upper of the positive derivative from $1+z$ through its real overhang and sum by the layer-cake tail (4). The remaining clipping is separately nonnegative. For fixed reference $a_0=1+z$, its supremum in the label phase of $[-S(a_0,Y)-p\,D_{\rm raw}(Y)]_+$ is a convex function of the overhang $p$, zero at the reference after positivity padding. The code uses outward convex chords and the same true capacity tail to bound it. No cancellation of clipping or exchange of parent phases is assumed.

These are the analytic lower and upper quantities compared in the chart scripts. They check the angular positivity/polygon constraints, the physical short and tall ambient maxima, the finite payments, and the rectangle's exact strict gap using rational trigonometric bounds and second-derivative interpolation. [The phase and cover chapter](proof-phases.md) lists the intervals and their separate assumptions.
