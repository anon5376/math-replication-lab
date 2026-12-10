# 3. Quartic parent bounds and harmonic gates

Let $Q=c/m$, $D=Q-4\in[.7,1.4]$, $\rho=24m/e^4$, and
$k=4\rho^{-1/4}$. Take the untouched squarefree quartic family
$F$ of size $N\ge(1-\eta)m$ from Steps 1–2 under $en<c$.
This conditional step works for $e\ge10^{120}$ at this concentration.
Put $\zeta=10^{-6}$ in addition to the shared constants.
The result, using actual first and tall parent counts, is
$$
 4.13696<k<4.24,\quad
 P_0<4.24,\quad h>D-.24,\quad
 (50/53)^4<\rho<.874+2\eta.
$$
The same family supplies the whole proof, including the finite
phase prefix and the subsequent offset graph.

## 1. Actual seed, and the quartic clipping case without a density assumption

Let $F$ denote the proposed quartic family of $N\ge(1-\eta)m$ canonical words on distinct weights in $[c,c+m-1]$. Write $d=e-1$, $k=4\rho^{-1/4}$, $s=Q-k$, and $D=Q-4\in[.7,1.4]$. Use seed margin $\ell=10^{-10}$, acute unweighted error $\delta=10^{-9}$, harmonic/clipping error $\epsilon=10^{-7}$, and linked-class error $\zeta=10^{-6}$.

Let $P=\partial F$ be the actual triples, $G\subset P$ those admitting a second translate below $c$, and $h=e|G|/m$. The actual low translates in distinct residues give $P_0+h<Q$. The ordinary shadow bound is $P_0\ge k(N/m)^{3/4}\ge(1-\eta)k$, by applying Loomis–Whitney to the ordered quartets. Thus $k<6$, $h\le s+6\eta$, $m>(2/243)e^4$. Counting subsets also gives $\rho\le1/(1-\eta)<1+2\eta$; in particular $k\ge4(1-\eta)$. No unconditioned four-frequency density cap is needed here.

Set $L_0=\lceil n/e^{1/4}\rceil$, and let $T$ be the $L_0$-th least Apéry value. We have $n\ge4N/d>2m/e$, so $e^2<L_0<m/e<|P|$ and $3m\le T<c$. The lower bound $T\ge3m$ follows because a word below $3m$ has degree at most two. The actual ball of the first $L_0$ residues grows by adding primitive costs below $c-T$ into the left part, of size at most $n$. Petridis bounds its four-fold cheap-axis sumset by $n^4/L_0^3$ residues. Tops with an earlier parent contribute at most $d(L_0-1)$. Both exceptions total $\le2ne^{3/4}<\eta m$. Tops in the first offset interval of width $\ell$ supply more than $L_0$ distinct parents of cost $\le3(Q+\ell)m/4$ by deleting the largest letter, since $dL_0/m\le Q e^{-1/4}+e/m<\ell-2\eta$. Put $t=\min(T/m,3Q/4)$. Thus every good top, except among at most $2\eta m$ missing grid sites, has all parents of normalized cost $\ge t$ and some primitive at least $Q-t-\ell$. Every primitive in it costs at most $Q-t+u$, where $u\in[0,1)$ is its normalized top offset. An actual deletion is tall exactly when the removed axis costs $>1+u$. A half-open prefix loses at most $2\eta+2/m$ from its ideal normalized good count.

For $Q\le5$ the strict seed bound $t>3$ proved in Step 1 implies $\theta=Q-t-1<D\le1$. For the rest of this paragraph consider $Q\ge5$. Let $\theta=Q-t-1$, $b=D/3$, and call an axis high if its normalized excess over 1 is at least $\theta-\ell$. Its all-axis fraction is $p$. If $\theta\ge1$, every good top before $1-\ell$ has a tall high and all high axes of any selected top there are tall. Hence $sp\ge1-\epsilon$. The true acceptance probability of independent ordered labels is $\tau=24N/d^4$, $|\tau-\rho|<2\eta$. Their ambient high occurrence expectation is $4p$; rejected tuples remove at most $4(1-\tau)$. Convert to $\rho$ times top-incidences, losing at most $16/e$ from $(d/e)^4$; discard the last offset strip at cost at most $4(\ell+2/m)\rho$; replace $h$ by $s$ with $6\eta$ allowance. This yields $\rho sp\ge4p-4(1-\rho)-\epsilon$. Eliminating $p$ gives $4\le s(4-3\rho)+6\epsilon$, since $4-\rho s>0$. But $s<1.401$, $k\le Q-1+\epsilon\le4.4+\epsilon$, hence $\rho>.68$ and $1.401(4-3\cdot.68)+6\epsilon<4$. Thus $\theta<1$ and $z=\max(b,\theta)<1$. This proof covers $\theta=1$ without asserting that its endpoints have negligible limiting mass.

## 2. The actual quartic linked high/upper deletion counts

Let $v=(D-\theta)/3=(t-3)/3$ and call an axis upper if its excess is at least $v-\ell$; let its fraction be $p_U$, so $p\le p_U$ because $\theta\ge D/4$ and $v\le\theta$. Each good top has a high from the seed and at least two upper: three nonupper axes would form a parent of cost strictly below $3+3v=t$. There is a tall high up to the common early offset $z$, allowing a first length loss $\ell$: before $\theta-\ell$ the seed high is tall; before $b$ the total forces some tall and past $\theta-\ell$ any tall is high. All high axes are tall before $\theta-\ell$, and all upper axes are tall before $v-\ell$. Thus the upper class has the same baseline through $z$, and a second guaranteed tall before $v-\ell$.

There are extra compulsory uncolored tall deletions before $(D-l\theta)_+/3$ for $l=1,2,3$. Indeed if at most $l$ are tall, then $Q+u\le4+4u+l\theta$ by the individual upper $1+\theta+u$ and the nontall cap $1+u$. Let
$
 a=\theta/D,\quad w=\max(1/3,a),\quad v'=(1-a)/3,\quad
 I=w+\sum_{l=1}^3(1-la)_+/3.
$
Thus the ideal actual uncolored demand is $D I$, and $h\ge D I-\delta$ with $I\ge2/3$. This yields $k\le4+D/3+\delta+6\eta<4.468$. For $a\in[1/4,1/3],[1/3,1/2],[1/2,1]$, the formulas for $I$ are $4/3-2a,2/3,(1+2a)/3$. We also have $a<1/D$ by the clipped-case exclusion.

The key improvement is to bound each color-defect capacity only on types that can actually be **good selected**. In all-axis probability units define
$
\begin{split}
 A_1&=4p[(1-p)^3-(1-p_U)^3],\\
 A_2&=6p^2(1-p)^2,\qquad A_3=4p^3(1-p),\\
 B_2&=6[p_U^2-(p_U-p)^2](1-p_U)^2,\\
 B_3&=4[p_U^3-(p_U-p)^3](1-p_U),\\
 J_c&=12p(p_U-p)(1-p_U)^2 .
\end{split}
$
These are ambient upper bounds, not a model of independent axes conditional on acceptance. For $A_1$, the single high needs at least one other upper among the remaining three labels, hence remove the all-outside-upper subcase. Similarly at exactly two or three upper axes, at least one must be high, hence the subtractions in $B_2,B_3$. The joint minimal pattern has precisely one high and two upper: H, upper-but-not-H, and two outside-upper. This yields $J_c$. Using all independent orders gives each ambient capacity in top units $\le$ the corresponding displayed probability divided by $\rho$ because $d^4\le e^4$.

Write $h'=h/D,\ B=(1/\rho)/D$. For $j=1,2,3$, count additional high tall memberships beyond the first during $u<\theta-\ell$; for the $l$-th extra, the missing good types have high count $1,\ldots,l$, each charged only for the missing extra. For $j=1,2,3$ upper extras during $u<v-\ell$, the first extra is compulsory and later misses are exactly the upper-two and upper-three types, counted with multiplicity. In their overlap, both baseline colors count independently and the baseline second upper is compulsory. Charge a fourth membership during that same region unless the minimal $J_c$ type occurs. Thus the following necessary inequalities hold:
$
\begin{split}
 h'&\ge I-\zeta,\qquad h'p\ge w-\zeta,\\
 h'p+B\sum_{\nu=1}^j(j+1-\nu) A_\nu&\ge w+j a-\zeta\quad(1\le j\le3),\\
 h'p_U+B\sum_{\nu=2}^j(j+1-\nu) B_\nu&\ge w+j v'-\zeta\quad(1\le j\le3),\\
 h'(p+p_U)+B J_c&\ge 2w+2v'-\zeta .
\end{split}
$
The empty upper sum at $j=1$ means zero. Joint tall-high and tall-upper occurrences can count the same primitive twice, exactly as in the left capacity $p+p_U$; different required extras are not collapsed into one. Each tally uses at most four prefix charges, allowing the baseline seed length difference and the two possible shortened extra cutoffs; $20\ell+50\eta+60/m<\zeta$ is below $\zeta/2$ for mesh, good-event, and seed losses. The possible proxy-height substitution costs at most $12\eta/D<\zeta/2$, so the same displayed $\zeta$ remains valid after that substitution. On the full band use $D_{\min}=.7$: check $(20\ell+50\eta+60/m)/.7<\zeta/2$, $12\eta/.7<\zeta/2$, and $\delta/.7<\zeta$. The non-four-high loss is unnormalized and still $4\ell+\eta+2/m<\zeta$.

There are also two finite selection constraints:
$
 \rho(1-2\eta)\le 1-(1-p)^4-4p(1-p_U)^3,\qquad
 \min(1,D(4a-1))\le (1-p^4)/\rho+\zeta .
$
The first is support of good tops in the at-least-one-high/at-least-two-upper event (their complement is no high or precisely one upper which is high). For the second, a selected four-high word costs at least $4+4(\theta-\ell)$, hence early selected offsets below $D(4a-1)-4\ell$ are not four-high. The actual selected interval clipped to $[0,1)$ loses at most $4\ell+\eta+2/m<\zeta$ from the displayed offset cap. A negative lower count is harmless, since the non-four-high probability is nonnegative. These are counts from **actual** selected words and hold for finite grids.

## 3. Robust structural exclusion and parent-count feedback

`numeric/08-quartic-structural-proxy.py` certifies the following stronger form, needed for feedback: there is no feasible quartet if there is **any proxy** $\kappa\in[4.24,4.468]$ such that
$
 h'\le 1-(\kappa-4)/D+6\eta/D,\qquad 1/\rho\le(\kappa/4)^4 .
$
Indeed use that upper cutoff for $h'$ in the linked inequalities, charging $6\eta/D$ within $\zeta$. All raw capacities $A_\nu,B_\nu,J_c$ are nonnegative and may be multiplied by the proxy $(\kappa/4)^4/D$. All selection constraints similarly relax with the proxy. The high baseline gives $p>.40$, and the upper $j=1$ baseline with $w+v'\ge5/9$ gives $p_U>.67$, since the maximum relaxed $s/D$ is $1-(4.24-4)/1.4$.

The exact certificate covers the rectangle in $(D,\kappa,p,p_U)$ at these bounds. On each box use $S=1-(\kappa_l-4)/D_h$, $R=(\kappa_h/4)^4$. Tighten nesting and the elementary lower fractions from the high/upper baselines or discard. To upper-bound a joint capacity on that box, let $t_{\max}$ be the upper fraction (one color or their sum), and $C_{\max}\ge0$ the upper raw defect probability. After replacing those two factors by their bounds, the normalized expression is
$
 t_{\max}+\big[(\kappa/4)^4 C_{\max}-(\kappa-4)t_{\max}\big]/D+\zeta .
$
Its bracket is convex in positive $\kappa$, so it is bounded by its larger value at the two $\kappa$-endpoints; divide that value by $D_l$ if nonnegative and by $D_h$ if negative. This keeps the common height and defect scale coupled. The box calculation remains entirely outward. Bound each binomial type by its maximum at the index fraction $j/4$ clamped to the relevant probability interval; when subtracting excluded types subtract only lower bounds. For example an upper on $A_1$ is the binomial-mode upper minus $4p_l(1-p_{U,h})^3$, and another is $4p_h[(1-p_l)^3-(1-p_{U,h})^3]$; take the smaller. Bound $J_c$ also using the maximum of $(p_U-p)(1-p_U)^2$ at $p_U=(1+2p)/3$, giving $16p(1-p)^3/9$ before the proxy factor. The lower–upper endpoints of the two latter support constraints are taken independently in the safe directions. In particular if $C=(1-p_l^4)R+\zeta<1$, the early non-four-high count implies $a\le(1+C/D_l)/4$; if $C\ge1$, this furnishes no $a$ condition. Finally eliminate $a$ by intersecting each of the three subintervals with the affine conditions in $w,v',I,a$ above. A box is rejected only if all three intervals are empty or an independently necessary support/height inequality already fails. Closed bisection of the remaining boxes finishes exactly. On $D\in[1,1.4]$ it visits 240,501 boxes at depth at most 48. The same calculation with rechecked lower-D error bounds covers $D\in[.7,.85]$ and $D\in[.85,1]$, visiting 431 and 5,949 boxes at depths 19 and 25 respectively. This is not a grid sample of candidate semigroups or unproved approximate interval arithmetic.

Apply the proxy first with $\kappa=k$ if $k\ge4.24$: $h\le Q-k+6\eta$, and $k<4.468$ was proved. Thus $k<4.24$, yielding $\rho>(4/4.24)^4=(50/53)^4$. For the parent count use the same exclusion **again**: if $P_0\ge4.24$, then $h<Q-P_0\le D-(4.24-4)$. With $\kappa=4.24$, the required capacity dominance follows from just-proved $k<4.24$. Thus $P_0<4.24$. The same proxy at $\kappa=4.24$ independently excludes $h\le D-.24$ because $1/\rho=(k/4)^4<(4.24/4)^4$. It would be invalid to infer $P_0<4.24$ just from $k<4.24$; this second certified proxy use is the feedback step.

## 4. Upper density via the genuinely improved prefix

Choose the primitive phase $\exp[i\pi(a_{\rm prim}/m-(Q+1/2)/4)]$ and let $\mu$ be one independent axis phase law, $s_j=\int z^j\,d\mu$. The actual prefix probability is $\alpha=6|\partial F|/d^3$ and acceptance probability $\tau=24N/d^4$. Thus
$
 \alpha/\tau=(d/e)P_0/[4(N/m)] < t_0+10^{-8},\qquad t_0=53/50 .
$
The four true accepted moments $W_j$ differ from reference semicircle moments $U_j=(2/\pi,0,-2/(3\pi),0)_j$ by at most $\gamma=3\eta$: $2\eta$ from grid removal, $16/m<\eta$ from rounding. The ordered rejected measure splits into the genuine failed-prefix product with independent last axis, plus rejection within the genuine prefix. For $x=|s_j|\le1$,
$
 |s_j^4-\tau W_j|\le(1-\alpha)x+\alpha-\tau
 \le(1-t_0\tau)x+(t_0-1)\tau+10^{-8}.
$
This inequality is monotone in $\alpha$, so uses no assumption $t_0\tau<1$ and no trimmable rejected mass. The plain residual radius is $1-\tau+\gamma$ after the reference conversion, and the preceding improved radius has total error $<\epsilon$.

For $\tau\ge R=.874$, the root-modulus comparisons take the largest permissible radii at $R$ for $x$ above their tested thresholds: the linear coefficient in $\tau$ is $t_0-1+|U_j|-t_0 x<0$. To shift the odd centers to $RU_j$, the same sign holds at the true $x$ by the unconditioned lower bound $x^4\ge R(|U_j|+1)-1-\gamma$ (certified with outward pi brackets). The exact root discs avoid zero in the correct real half planes. Fourth-root-of-unity rotation makes the first branch principal; reflection locates the third in one of its two upper branches as usual.

`numeric/09-quartic-finite-phase.py` checks the two ordinary positive-measure witnesses for these finite radii. The actual measure $\mu^{*4}-R\omega_F$ is positive of mass $1-R$ since $\tau\ge R$; it is crucial that $\omega_F$ is the actual finite accepted law. Lower moments use the reference forcing less $R\gamma\sum\|v_j\|_1$. Upper expectations use the harmonic maximum principle on the root disks and rational quarter-circle covering with derivative-zero extremum curvature error; each proposed boundary fourth root has its residual and correct branch verified exactly. Both strict expectation contradictions remain. Therefore $\tau<.874$ and $\rho<.874+2\eta$. As $(4/4.13696)^4>.874+2\eta$, we get the claimed lower bound on $k$.

## 5. Height gates for the parent graph

In the same prefix argument, if $P_0\le4.18$, then
$\alpha/\tau\le209/200+10^{-8}$ by the exact probability ratio.
Use $R=.871$ and $t_0=209/200$ in place of $R=.874$ and $t_0=53/50$.
The two certified phase gaps are $>.002$ and $>.108$
(see `numeric/10-quartic-parent-phase-gate.py`), so
$\rho<.871+2\eta$. Thus whenever $k\le4.1405$ the inequality
$(4/4.1405)^4>.871+2\eta$ proves $P_0>4.18$.

Also, the strengthened rank-four first shadow in Step 1 gives
$$
 P_0\ge k(1-\eta)^{3/4}\exp\big((1/18-\eta)^2/6\big)
      > (1945/1944)k.
$$
The strict comparison uses the first three terms of the exponential
series. Both statements use actual parents of the same untouched
family. Use $L(k)=4.18$ on the closed first branch
$[4.13696,4.1405]$, and $L(k)=(1945/1944)k$ on the closed second
branch $[4.1405,4.24]$. This gives $h\le 4+D-L(k)$ on each.
Check the endpoint powers and the entropy constants with
`numeric/13-quartic-entropy-gate.py`. The necessary seed root is
$1/4\le a=\theta/D\le\min(1,1/D)$.

## 6. Why the phase arithmetic encloses the whole continuous disks

Write $F_u(z)=\sum_{j=1}^4\operatorname{Re}(u_j z^j)$ on the unit
circle, and likewise $F_v$. For any $\tau\ge R$ the nonnegative
measure $\mu^{*4}-R\omega_F$ has mass $1-R$, where $\omega_F$ is
the true finite accepted phase law. The sum
$\sum_j\operatorname{Re}(u_j s_j+v_j s_j^4)$ is consequently at least
$\min F_u+(1-R)\min F_v+R\int F_v\,d\omega_F$. The latter integral
is bounded from below by the reference first and third semicircle
moments, less their finite error. These are the lower bounds in the
phase code; the sums inside the upper bounds range over the actual
root branches.

On even harmonics, the prefix and derivative comparisons bound
$s_j$ by a disk $|s_j|\le d_0<1$. Maximize
$\operatorname{Re}(u_j s_j+v_j s_j^4)$ on its boundary by
the harmonic maximum principle. On odd harmonics the rational
radicand disk $|y-A|\le E$ is in the right half-plane with
$A-E>1/20$, and the chosen fourth-root branch is analytic there.
For $j=1$ use its principal root, and for $j=3$ set
$s_3=e^{i\pi/4}y^{1/4}$ or $e^{3i\pi/4}y^{1/4}$.
The same principle gives a boundary maximum for the holomorphic
linear combination in those coordinates. Rotation by a fourth root
of unity first makes the $j=1$ branch principal; conjugation if
needed makes the third branch one of the above, without changing
the reference moments or their error allowance.

Use $(1-t^2+2it)/(1+t^2)$ for $t=j/H$ on each quarter circle,
$H=128$, with the next quarter supplying the endpoint. Every point
is at angular distance at most $1/H$ from a sample since the
angular derivative has magnitude at most 2. At an actual
extremum the derivative is zero. If the second derivative is at
most $B$ in absolute value the error is at most $B/(2H^2)$.
For phase minima one can take
$B=\sum_jj^2(|\Re u_j|+|\Im u_j|)$; for the even maximum take
$d_0\|u_j\|_1+16d_0^4\|v_j\|_1$.
For $y=A+Ee^{it}$ use $g=A-E\in(0,1)$ to bound the second
derivative by
$$
 \|u_j\|_1\left(\frac{E}{4g}+\frac{3E^2}{16g^2}\right)
   +\|v_j\|_1 E ,
$$
from the first two derivatives of $y^{1/4}$. Complex coefficients
of the two trigonometric witnesses are fixed rational pairs in the
checker; no optimization is part of this proof step.

For each fourth-root guess $z$, the verifier requires
$\Re z>3/10$, $\Re z^2>1/20$, and $|z^4-y|<10^{-8}$ (it
uses the larger $\ell^1$ norm in this last test). If $z_0$ is
the principal fourth root, then $\Re z_0^2\ge\sqrt{\Re y}>1/5$
and $\Re z_0>2/5$. Thus
$|z^4-y|=|z-z_0|\,|z+z_0|\,|z^2+z_0^2|>|z-z_0|/10$,
so the verifier adds at most $10^{-7}\|u_j\|_1$ to its sampled
upper bound. The rotations $\exp(i\pi/4),\exp(3i\pi/4)$ are
enclosed by the tested rational bracket for $1/\sqrt 2$.
The final strict separating gaps follow for both branches, with
no assertion based on a numerical fourth root or a sampled grid alone.
