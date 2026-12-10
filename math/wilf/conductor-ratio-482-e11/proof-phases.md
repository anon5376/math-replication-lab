# Phase exclusion and the closed covers

The starting measures are the actual laws in [the rank chapter](proof-rank.md). The phase bounds use $\mathrm{FEPS}=.00057$; the $6.3\cdot10^{-9}$ quantity in the height expressions is not a phase tolerance.

## 1. Coarse and fine positive-law tests

In a coarse test assume $\rho\ge R$, and use the positive measures $\mu$ and $\mu^{*4}-RW$. The latter is positive by decreasing the actual accepted coefficient. For the projected bounds around $R U_l$, start with
$$
 |\mu_l^4-\rho U_l|\le \rho(T-1)+(1-\rho T)|\mu_l|+\mathrm{FEPS}.
$$
Moving the center from $\rho U_l$ to $R U_l$ changes the bound by at most $(\rho-R)|U_l|$. The correction decreases with $\rho$ once $T|\mu_l|\ge T-1+|U_l|$. For odd modes the unconditioned bound supplies the needed lower radius in the relevant density range. For even modes the positive-root upper test only needs this monotonicity above the proposed upper radius, where $T|\mu_l|>T-1$. Thus the two-measure argument at the reference density is valid without manufacturing a rejected prefix for that reference density.

For any trigonometric polynomial, its expectation against a positive measure is at least its circle minimum times the measure's mass. The coarse verifiers apply this to two explicit polynomials, and compare the corresponding upper expectation with the projected disks for each $\mu_l,\mu_l^4$. At a proposed odd root, the correct branch and fourth-power residual are checked arithmetically. The lower circle minima and upper disc boundary maxima use rational circle parametrizations and explicit interpolation bounds. The wide coarse cut at $\rho=.879$ is [03](certificates/03-wide-coarse-density.py); [05](certificates/05-lower-coarse-phase.py) and [15](certificates/15-density-high-end.py) are the stronger coarse cut at $.875$ when $t\le1.05020$.

For the fine test we actually have $\rho T<1$. Trim the actual rejected prefix as in the rank chapter, giving the four positive measures $\mu,A,B,C$. In a fixed harmonic write $z=\mu_l,\ b_l=B_l,\ c_l=C_l$. Then
$$
 A_l=z^3-b_l,\qquad c_l=z^4-\rho W_l-b_lz.
$$
To make the finite certificate explicit, let $u_l,f_l,g_l,h_l$ be the displayed complex coefficients of the four trigonometric probes. The circle minima give a lower bound for their total expectation using the true masses $1,\rho T,1-\rho T,\rho(T-1)$, plus the known forcing after adding the term $\rho\Re(h_lW_l)$. For any complex $M_l$ and any center $k_l$ for the enclosing $\rho W_l$ interval, a corresponding upper bound for one harmonic is
$$
\begin{split}
 &\Re\big(u_lz+f_lz^3+(h_l-M_l)z^4+M_l k_l\big)\\
 &\quad +(1-\rho T)\big|g_l-f_l-(h_l-M_l)z\big|
       +\big(\rho(T-1)+|\rho W_l-k_l|\big)|M_l|.
\end{split}
\tag{10}
$$
This follows by substituting $A_l$ and replacing $M_l c_l$ by its positive-mass bound. The optimizer for $M_l$ is only a proposal; any value gives the exact bound. The verifiers bound (10) throughout each permitted complex $z$-box by polynomial residual and curvature inequalities. If its four upper caps sum to less than the lower expectation, no actual phase law can be in the underlying density interval.

In the fine ranges used here the first and third fourth powers have strictly positive and strictly negative real parts respectively by the unconditioned disk. Rotate by a fourth root of unity to choose the first principal root. This leaves the quartic sum and the validity of the genuine measures unchanged. Conjugate if necessary; there are then two third-root quadrants, centered at $\pi/4$ and $3\pi/4$. The even radii are below .6. [06](certificates/06-lower-fine-phase.py) excludes all remaining $\rho\in[.835,.875]$ when $t\le1.05020$. On the upper conductor strip [16](certificates/16-density-fine.py) covers $[.845,.875]$ at that same t bound, so together with [15](certificates/15-density-high-end.py) it excludes any $\rho\ge.85,\ t\le1.05020$ in the actual $\rho<.879$ range. The latter implication is independent of the mark $z$.

## 2. Upper strip: physical first root and both high third roots

On $4.75\le Q\le4.82$, the true scalar checks [11](certificates/11-upper-scalar-and-z.py) and [12](certificates/12-upper-high-orientations.py) give $.8<\rho<.879$, $t<1.061$, $.25\le z<.6137$. The initial odd disc makes $|\mu_1|>.76$ and the first phase less than .097 radians from one of the four fourth-root directions. For the marked proof the physical first direction must actually be near zero, not merely rotatable. This part uses the real primitive costs.

Write $a=(Q-4+1/2)/4\in[5/16,.33]$, $y_i=v_i-1$, $\sum y_i=Q-4+u$. A real primitive phase is $\pi(y_i-a)$.
* At least two $y_i\le(Q-4+u)/3$, so their cosines exceed .508. The actual accepted real mean is therefore at least $(2\cdot.508-2)/4$, even when the other two slots pay their worst costs. The rejected marginal has mass $1-\rho$. This excludes the first root at $-1$.
* Since the actual grid has mean $<1/2$ and only nonnegative offsets are removed, the accepted mean of $y_i-a$ is at most $\eta/[8(1-\eta)]$. The bound $\sin(\pi x)\le\pi x+(\pi a)^3/6$ for $x\ge-a$, followed by the genuine rejected marginal, excludes the first root at $+i$.
* For the root at $-i$, minimize the per-word sine sum with $f(y)=\sin(\pi(y-a))$. If a pair has total $s'\ge2a$, merging it into one cost and zero does not increase its sine sum, by the product-to-sum formula and cosine monotonicity for $0\le |y-y'|\le s'\le1.82$. Repeating with the merged part gives a lower bound $-3\sin(\pi a)+\sin(\pi(Q-4+u-a))$. If no pair can be merged, each $y\in[0,2a]$, so $f'(y)\ge\pi\cos(\pi a)$ yields the lower bound $-4\sin(\pi a)+\pi\cos(\pi a)(Q-4+u)$. Use their minimum. A common explicit lower for $u\le1/4$ is $-4(.862)+(333/106)(.508)(.75+u)-.02$; for $u\ge1/4$ it is $-3(.862)+\sin(\pi(.49+u))$. The integrated last sine term is at least $-.22$. Dividing by four, paying $2\eta+10/m$ for actual omissions and mesh, gives accepted imaginary mean $>-.67$. The genuine rejected marginal then excludes $-i$. All numerical comparisons are in [02](certificates/02-canonical-rank-constants.py) and [12](certificates/12-upper-high-orientations.py).

To exclude the high third orientations, let $a_1=|\mu_1|$ and rotate just for the following moment inequality so that the first moment is $a_1$. Let $z_2=x+iy$ and $z_3$ be the second and third moments in this frame, and $v=|z_2|$. The order-two disk $|z_2-a_1^2|\le1-a_1^2$ gives
$$
 x\ge\frac{v^2+2a_1^2-1}{2a_1^2}.
$$
The Gram matrix of $\cos(\vartheta/2),\sin(\vartheta/2),\cos(3\vartheta/2)$ gives
$$
 1+\Re z_3\ \ge\
 \frac{(a_1+x)^2}{1+a_1}+\frac{y^2}{1-a_1}.
$$
The right side is at least $(a_1+v)^2/(1+a_1)$ when $a_1+v+x>1$: its difference from that value is
$2a_1(v-x)(v+x-(1-a_1))/(1-a_1^2)$.
The verified first lower radius and the actual lower even modulus from the tally imply this condition.

For each density cell, the third-fourth-power disc confines the phase of $\mu_3$ to four sectors around $\pm\pi/4,\pm3\pi/4$. The sector width is checked on the whole radial interval: away from the sectors the squared distance of $\mu_3^4$ from its center $-2\rho/(3\pi)$ exceeds the squared allowed radius by a polynomial checked on exact Bernstein subintervals. The first angle bound from the same density cell, followed by the above Gram inequality, rejects the sectors around $\pm3\pi/4$. In the rotated real-first frame those sectors would force $\Re z_3\le-X\sin f$, where $X$ is the checked third radius lower and $f>0$ is the checked excess angle beyond $\pi/2$; the other endpoint stays below $\pi$. The resulting opposing real inequalities have strictly positive separation in the 79 density intervals and their 5056 radial subintervals in [12](certificates/12-upper-high-orientations.py). Only the two physical low orientations remain.

## 3. Actual upper-strip density prerequisites

For $Q\le4.8,\ z\le.36$ and $Q\ge4.8,\ z\le.35$, [14](certificates/14-early-shelf-t-gate.py) compares the real forward cheap shelf and centered tall tally at hypothetical $\rho\ge.85$ with $T=1.05020$. It forces $t\le1.05020$; the coarse/fine implication above then proves $\rho<.85$ on just those rectangles. [17](certificates/17-negative-left.py) excludes the real left ranges $z\le.303$ when $Q\le4.8$ and $z\le.294$ when $Q\ge4.8$, using their genuine density premise and the even tally.

Do not continue the .85 cap into the three middle rectangles. Instead use the exact union
$$
 [.8,.85]\cup[.85,.855]\cup[.855,.865]\cup[.865,.879].
$$
In the last three intervals, the independent positive-law implication gives actual $P_0=4t>4.20080$. Use that larger lower prefix cost in the tall part of the real budget (1). In the first interval use the genuine $4G_4\rho^{-1/4}$ shadow bound, with the .85 endpoint. Each interval also drives its own real tally ceiling for t and its own reciprocal first and third support. Neither substituting $\rho=.85$ for the whole domain nor mixing a small density's rank bound with a different interval's reciprocal polygon is part of this argument.


### Reciprocal domains and continuum checks

For the first reciprocal, the actual first-fourth-power disc supplies a lower $|\mu_1|$ and an angle bound, while $|\mu_1|^2\le(1+D_2)/2$ follows from $|\mu_2-\mu_1^2|\le1-|\mu_1|^2$. This encloses $1/\mu_1$ in the displayed rectangle. The third radial and angle bounds enclose the positive low arc; the negative charts often use a tighter polygon intersected from linear support caps.

The key domain check for that polygon fixes the *actual* reciprocal $R_3=1/\mu_3$. The squared feasibility residual is
$$
 \left|R_3^{-4}+\frac{2\rho}{3\pi}\right|^2
 -\left(\rho(T-1)+\frac{1-\rho T}{|R_3|}+\mathrm{FEPS}\right)^2 .
$$
Its $\rho^2$ coefficient is $(2/(3\pi))^2-(T/|R_3|-(T-1))^2<0$ on the checked actual radial domain. Thus a positive lower residual at both endpoints of a real density band excludes that reciprocal on the entire band. The exact rectangle bounds used to eliminate points outside the polygon are conservative on both endpoints; no concavity is claimed for artificial roots outside the true radial domain. At fixed $Q,z$ the marked score tests are affine in the two reciprocals, so it suffices to use the proved polygon vertices.

For the continuum in $Q,z$, the mandatory slot integral against a nonnegative multiplier $T(u)$ is zero at a nonpositive endpoint and has derivative $T$ at a positive endpoint. A fixed-center tangent with error at most $\sup|T'|$ times the squared endpoint change divided by two bounds it below. If the endpoint crosses zero, the same lower tangent remains valid by nonnegativity. The real hinge is handled by its convex tangent. Ambient maxima and the earlier-parent derivative bounds use the elementary interpolation cap $\max(f(a),f(b))+\sup|f''|(b-a)^2/8$ on each cell; trigonometric curvatures are bounded by their coefficient norms and rational bounds on $\pi$. These checks are over intervals and polygons, not a sampling assumption.

## 4. Closed low-orientation charts

The chart polynomials, actual reciprocal polygons, and finite expenses are verified with the semantics of [the marked-score proof](proof-quartic.md). Here are exactly the closed ranges needed; the $Q=4.8$ line is included in both descriptions.

* **Positive low, all upper-strip $Q$:** $[.25,.29]$ is analytically empty with the actual early density cap in [24](certificates/24-tail-and-positive-start.py). [19](certificates/19-positive-typed.py) covers $[.29,.32]$ and $[.31,.36]$ with the explicit density responses. [18](certificates/18-positive-affine.py) covers $[.36,.385]$, $[.38,.42]$, $[.40,.44]$, $[.44,.48]$, $[.46,.52]$, $[.52,.56]$, $[.54,.6137]$.
* **Negative low, $4.75\le Q\le4.8$:** apply [17](certificates/17-negative-left.py) through .303; [23](certificates/23-negative-early-raw.py) on $[.303,.3135]$ and $[.3135,.324]$; [22](certificates/22-negative-early-extension.py) on $[.324,.342]$ and $[.342,.36]$; [20](certificates/20-negative-middle.py) on $[.36,.385]$ and $[.375,.40]$.
* **Negative low, $4.8\le Q\le4.82$:** apply [17](certificates/17-negative-left.py) through .294; [23](certificates/23-negative-early-raw.py) on $[.294,.3045]$ and $[.3045,.315]$; [22](certificates/22-negative-early-extension.py) on $[.315,.332]$ and $[.332,.35]$; [20](certificates/20-negative-middle.py) on $[.35,.385]$; [21](certificates/21-negative-late-bridge.py) on $[.385,.42]$.
* **Common negative tail:** [21](certificates/21-negative-late-bridge.py) covers $[.40,.44]$, and [24](certificates/24-tail-and-positive-start.py) covers $[.43,.46]$, $[.45,.48]$, $[.47,.51]$, $[.50,.57]$, $[.54,.6137]$. These checks do not assume the early .85 cap.

[25](certificates/25-rational-cover.py) checks the exact complete interval unions. The positive and negative signs exhaust the two physical low roots and the preceding section excludes the high roots. Thus no quartic failure remains on the upper strip. The lower quartic and cubic arguments furnish all other conductors and multiplicity ranges, completing the theorem.
