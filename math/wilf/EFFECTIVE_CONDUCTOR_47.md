# An explicit generator cutoff through conductor ratio 47/10

**Theorem.** Every numerical semigroup with embedding dimension $`e\ge10^{240}`$, multiplicity $`m`$, conductor $`c\le47m/10`$ and $`n`$ elements below conductor satisfies $`en\ge c`$. This does not certify smaller dimensions or settle general Wilf.

Below we prove the strip $`4<c/m\le47/10`$ directly. For $`c\le4m`$ we use the [certified universal depth-four theorem](https://conjectures.io/results/fd12daa7-2b0e-460f-a805-f9ba6d9fede4). The other Wilf input is the [earlier explicit cubic multiplicity range](https://github.com/anon5376/math-replication-lab/blob/412ba84e7240eab309cae041b04ad3ff96765bd3/math/wilf/STRONGER_CUBIC_BOUND.md), which includes $`m\le e^3/15`$ at these dimensions. We use the [Plünnecke–Petridis inequality](https://arxiv.org/abs/1101.3507), Kruskal–Katona in its continuous form and the rational checks linked below. No finite threshold at ratio 9/2 is assumed and no semigroups are enumerated.

## 1. Finite concentration and both cubic branches

Choose the least-weight nonmultiplicity word for each residue modulo $`m`$, breaking ties by lexicographic order. This gives one word for each Apéry value. Every divisor of a selected word is selected: a smaller weight in its residue, or a lexicographically earlier tie, would extend to an improvement of the original word. The greatest Apéry value is $`c+m-1`$. A repeated-coordinate word can be charged to a lower word by deleting one repeated axis; the original has at most five letters, so a lower word has at most four such inverse choices. Low Apéry words number at most $`n`$. This explains the uniform $`6n`$ exceptional-row bound below.

Assume failure at $`Q=c/m\in(4,47/10]`$. Use $`d=e-1`$, missing-grid bound $`\eta=10^{-24}`$, seed margin $`\ell=10^{-10}`$, profile error cap $`\delta=10^{-9}`$, and generous phase/cubic error $`\epsilon=10^{-7}`$. Failure gives $`m>e^3/15`$ by the cited cubic multiplicity theorem. The canonical Apéry ranks are at most five because all nonmultiplicity primitive weights exceed $`m`$. The low or nonsquarefree rows number at most $`6n<29m/e`$. A squarefree top family at rank $`j`$ with $`N_j`$ words has at least $`jN_j^{(j-1)/j}/(j!)^{1/j}`$ distinct low parents. Thus at $`j=4,5`$ its share is at most $`4(m/e^j)^{1/(j-1)}`$ by the exact endpoint prefactor check. For $`m\le e^{7/2}`$ the noncubic share is $`\le44/e+4e^{-1/6}+4e^{-3/8}<\eta`$; for $`e^{7/2}<m\le e^{9/2}`$ the nonquartic share is $`\le29/e+e^{-1/2}+4e^{-1/8}<\eta`$. Larger $`m`$ forces $`(1-\eta)m`$ squarefree rank-five tops, whose actual first shadow alone requires $`n\ge5(1-\eta)m/d>Qm/e`$. It follows that a single cubic or quartic squarefree top family $`F`$ has $`N=|F|\ge(1-\eta)m`$, distinct top weights on $`[c,c+m-1]`$.

For its rank $`j\in\{3,4\}`$ write $`\rho=j!m/e^j,\ k=j\rho^{-1/j},\ s=Q-k`$. The finite unconditioned moment caps are $`\rho<.914,.907`$, respectively; the proof is given below and uses only the near-full top grid. Let $`P=\partial F`$ be the actual immediate parents, $`G\subset P`$ those with a second translate strictly below conductor, and $`P_0=e|P|/m,\ h=e|G|/m`$. The distinct residues of parents yield $`P_0+h<Q`$; the first shadow gives $`P_0\ge(1-\eta)k,\ k<5`$, so $`h\le s+5\eta`$.

The finite seed is the $`L_0`$-th smallest Apéry value $`T`$, $`L_0=\lceil n/e^{1/j}\rceil`$. We have $`e^{j-2}<L_0<m/e<|\partial F|`$ by the rank/multiplicity estimates and $`n\ge jN/d>2m/e`$. Thus $`(j-1)m\le T<c`$. For the actual order-$`L_0`$ ball of least representatives, adding axes cheaper than $`c-T`$ remains below conductor; Plünnecke–Petridis bounds $`j`$-fold cheap residues by $`n^j/L_0^{j-1}`$. Tops with an earlier than $`T`$ parent number at most $`d(L_0-1)`$. The total exceptional fraction is therefore $`\le2ne^{1-1/j}/m<\eta`$. The first top-offset interval $`[0,\ell)`$ supplies more than $`L_0`$ distinct parents of weight at most $`(j-1)(Q+\ell)m/j`$ by deleting a largest axis, because $`dL_0/m\le Qe^{-1/j}+e/m<\ell-2\eta`$. Set $`t=\min(T/m,(j-1)Q/j)`$. The good subfamily leaves at most $`2\eta m`$ missing grid points; its parents all weigh at least $`t`$, at least one axis weighs at least $`Q-t-\ell`$, and every axis weighs at most $`Q-t+u`$ in units $`m`$, where $`u`$ is the normalized top offset from $`Q`$. A deletion is tall exactly for removed axis cost $`>1+u`$. A half-open offset interval loses at most $`2\eta+2/m`$ from its ideal good count.

**Cubic clipped case.** Put $`\theta=Q-t-1,\ b=(Q-3)/2,\ v=(t-2)/2`$; let $`p`$ be the fraction of axes of normalized cost at least $`1+\theta-\ell`$, the high axes. If $`\theta\ge1`$, each good top before $`1-\ell`$ has a tall high, and all high axes of any selected top before this cutoff are tall. Thus $`sp\ge1-\epsilon`$, using $`h\le s+5\eta`$. The full ordered triple expectation of high occurrences is $`3p`$. Rejected tuples remove at most $`3(1-\tau_3)`$, $`\tau_3=6N/d^3`$, $`|\tau_3-\rho|<2\eta`$. Changing the finite normalization $`(d/e)^3`$ costs at most $`9/e`$ after multiplication by $`\rho`$, discarding the last $`\ell`$-strip costs at most $`3(\ell+2/m)`$ in top units, and replacing $`h`$ by $`s`$ costs at most $`5\eta`$. This yields $`\rho sp\ge3p-3(1-\rho)-\epsilon`$. Eliminating $`p`$ gives $`3\le s(3-2\rho)+5\epsilon`$. Since $`s\ge1-\epsilon`$, $`k\le3.7+\epsilon`$, so $`\rho>.53`$. If $`k\le10/3`$, we have $`\rho\ge(9/10)^3,\ s\le1.7`$, bounding the product by $`2.6214`$. If $`k>10/3`$, then $`s<41/30,\ \rho>.53`$, bounding it by $`2.65134`$. Both are strictly below three even after the error. This is the coupled split, not a false independent bound on $`s`$ and $`\rho`$.

**Cubic unclipped case.** If $`\theta<1`$, at least one tall is compulsory up to $`\max(b,\theta)`$, up to the seed margin; two up to $`v`$; three up to $`t-(Q+1)/2`$ if positive. Indeed two nontall axes would have a pair cost $`\le2+2u<t`$ when $`u<v`$, and each primitive has cost $`\ge2t-Q-u`$ by summing its two containing parent pairs. The first two strips require $`s+5\eta\ge3(Q-3)/4-\delta`$; the strips using first endpoint $`b`$ give $`h\ge3t/2-3-\epsilon`$. Thus $`z_c=Q-3-2s/3\in(2\epsilon,.851)`$ and $`\theta\ge z_c-\epsilon`$. There is a tall high throughout $`[0,b)`$ (from the seed before $`\theta-\ell`$, from any tall afterward). Throughout $`[0,z_c-2\epsilon)`$ every high is tall. Charging the extra second and third high only (beyond the first), even where this range extends past $`b`$, and using the exact one-high capacity $`3p(1-p)^2/\rho`$ and one-or-two-high capacity $`3p(1-p)/\rho`$, gives
```math
sp\ge b-\epsilon,\qquad
(p+2j/3)s+\frac3\rho p(1-p)(j-p)-\frac{2j+1}{2}(Q-3)\ge-10\epsilon,\quad j=1,2 .
```
The losses are the at most three mesh/exception losses $`(2\eta+2/m)`$, two excess lengths reduced by $`2\epsilon`$, and $`5\eta`$ from $`h`$. Use the unconditioned $`k>3.091`$ and ordinary shadow to get $`p>.525`$, $`\rho^{2/3}>.40`$. By the exact derivative checks, the $`j=1`$ left side increases with $`\rho`$ for $`p\ge.525`$, and $`j=2`$ increases for $`p\ge.89`$. Increase $`\rho`$ to $`.914`$ and separately increase $`s`$ to $`Q-3.091`$. For $`j=1,p\le5/6`$ enlarge to $`Q=4`$. Use its tangent at .525 up to $`2/3`$ (the polynomial is concave there), then its endpoint maximum on $`[2/3,5/6]`$ (convex). For $`p\in[5/6,.89]`$ enlarge $`j=1`$ to $`Q=47/10`$ and use convexity. For $`p\ge.89`$ enlarge $`j=2`$ to $`Q=4`$, where its $`p`$-derivative is negative after .89. [Checker C](effective-47/verify_47_c.py) gives the largest upper bound $`-.0099765\ldots<-10\epsilon`$. In particular the high-$`p`$ switch is .89, not the old .9. This accounts for finite clipping at 4.7, leaving only rank four.

## 2. Finite ordinary-prefix and tall-prefix inequalities

For quartics put $`D=Q-4,\ \theta=Q-t-1,\ z=\max(D/3,\theta),\ w=z/D`$. The mandatory early tall-deletion profile is the measure $`\xi`$ that is Lebesgue on $`[0,z]`$ plus Lebesgue on initial $`[0,Dh_l]`$, $`h_l=(1-lw)_+/3,\ l=1,2,3`$. Indeed before $`D/3`$ the sum forces a tall; before $`\theta-\ell`$ the seed does. If at most $`l`$ deletions were tall, the total could only be $`Q+u\le4+4u+l\theta`$, from the individual upper $`1+\theta+u`$ and nontall cap $`1+u`$. Thus each extra prefix forces the next distinct tall. These prefixes lie inside the first. Set
```math
i=w+\sum_l h_l,\quad I=Di,\quad a_j=w^j+\sum_l h_l^j\ (j=2,3).
```
We have $`i=2/3`$ on $`[1/3,1/2]`$ and $`i=(1+2w)/3`$ on $`[1/2,1]`$. The initial ideal count loses at most $`\ell`$ and each of up to four intervals at most $`2\eta+2/m`$: the unweighted demand gives $`h\ge I-\delta`$. In particular $`I\ge2D/3,\ I\ge(D+2z)/3,\ P_0\le4+D/3+\delta`$.

Equip independent primitive labels with phases $`\exp[i\pi(a/m-(Q+1/2)/4)]`$ for primitive weight $`a`$; let $`\mu`$ be one label's law and $`s_j=\int z^j\,d\mu`$. The genuine ordinary prefix probability is $`\alpha=6|P|/d^3`$, while acceptance probability is $`\tau=24N/d^4`$, with actual accepted product law $`\omega_F`$. Thus
```math
\frac{\alpha}{\tau}=\frac{(d/e)P_0}{4(N/m)}
 \le \frac{T_0+\delta/4}{1-\eta}< T_0+10^{-8},\qquad T_0=127/120 .
```
Here $`|\tau-\rho|<2\eta,\ \tau<.908`$. Its four actual moments $`W_j`$ differ from the reference semicircle moments $`U_j=(2/\pi,0,-2/(3\pi),0)_j`$ by at most $`\zeta=3\eta`$, through missing-grid loss $`2\eta`$ and rounding $`16/m<\eta`$.

In general when $`\alpha/\tau\le T_*`$ and $`T_*\tau<1`$, let $`B_0`$ be the actual failed-prefix triple phase submeasure and trim it by $`(1-T_*\tau)/(1-\alpha)\le1`$. The resulting $`B`$ has exact mass $`1-T_*\tau`$, $`A=\mu^{*3}-B`$ is positive of mass $`T_*\tau`$, and $`C_{\rm rej}=\mu^{*4}-\tau\omega_F-B*\mu`$ is positive of mass $`(T_*-1)\tau`$. Positivity follows since the fourth independent label is unrestricted on prefix failure and every acceptance passes the prefix. Thus for every harmonic
```math
|s_j^4-\tau U_j|\le1-\tau+\zeta,\qquad
 |s_j^4-\tau U_j|\le (T_*-1)\tau+(1-T_*\tau)|s_j|+\zeta .
```
The finite law subtracted here is always $`\omega_F`$, not the continuous reference law. For the coarse phase check use $`T_*=T_0+10^{-8}`$; replacing it by $`T_0`$ costs at most $`10^{-8}+\zeta<\epsilon`$. For even $`j=2`$ one can also replace $`\tau`$ by $`\rho`$ at additional cost $`2\eta`$, since the coefficient $`T_0-1-T_0|s_j|`$ has magnitude $`\le1`$. Thus with the density variable $`\rho`$ the even inequality has error at most $`10^{-8}+5\eta<\epsilon`$.

**Coarse density cap.** [Checker A](effective-47/verify_47_a.py) uses a two-positive-measure certificate, with $`Q_*=47/10,\ R=7/8,\ T_0=127/120`$, all projection/root radii enlarged by $`+\epsilon`$, and the correct lower finite forcing loss $`R\zeta\sum\|v_j\|_1`$. Here are the reductions used. When $`\tau\ge R`$, the expression $`\tau(T_0-1+|U_j|)+(1-T_0\tau)x+\epsilon`$ for $`x=|s_j|`$ decreases with density once $`x>(T_0-1+|U_j|)/T_0`$. This holds at all tested root thresholds; for odd $`j`$ the actual root also satisfies it by $`x^4\ge R(|U_j|+1)-1-\zeta`$. Hence the same sign applies after shifting odd radicand targets from $`\tau U_j`$ to $`RU_j`$ with the triangle inequality. Outward pi bounds produce the validated even root bound and odd branch disks. Rotation by a fourth root of unity makes the first principal and conjugation makes the third in one of its two upper branches. Use the real polynomial lower bound on $`\mu`$ and the positive residual $`\mu^{*4}-R\omega_F`$ of mass $`1-R`$. Boundary evaluation in these branch disks is justified by the harmonic maximum principle and analytic fourth roots. The curvature bounds certify the maximum over the entire angle, and each approximate sampled fourth root is verified exactly before use. The finite gaps are $`>.0020,.110`$; thus $`\tau<7/8`$, $`\rho<R_b=7/8+2\eta`$, $`k>\chi=4.13578`$. In particular
```math
z\le D-\frac32(\chi-4-\delta-5\eta),\qquad
1/3\le w<.71 .
```
This follows from $`I\ge(D+2z)/3,\ I-\delta\le h\le Q-k+5\eta`$ and $`D\le .7`$, not from an assumed small parent window.

## 3. Actual finite harmonic profile and strict prefix feedback

Let $`\Gamma`$ be the phase submeasure of the first three independent labels on the **tall** parent event, of mass $`6|G|/d^3`$. For any real shift $`a`$, the nonnegative harmonic $`H_a(u)=1+\cos(2\pi(u-a))`$ is a function on the whole product phase circle (square the phase at $`u`$ and take the real part after multiplication by $`-e^{-2\pi i a}`$). Its ambient $`\Gamma*\mu`$ integral is at most $`(6|G|/d^3)(1+|s_2|)`$. A good selected quartet with $`r_u`$ tall deletions contributes exactly $`3!r_u`$ ordered accepted versions to this actual prefix event, each of ambient mass $`1/d^4`$. All other contributions are nonnegative. Canceling $`6/d^4`$ gives
```math
d|G|(1+|s_2|)\ge\sum_{\text{good tops}} r_u H_a(u).
```
After division by $`m`$, using $`e`$ in $`h`$ only weakens it. Each term uses the extension offset $`u`$ in the actual parent-specific primitive interval $`[Q-w_B,Q-w_B+z]`$, where $`w_B`$ is the normalized cost of that parent; there is no common absolute interval assumption. Weighted Riemann error is at most $`10/m`$ per prefix (supremum two, total variation $`<8`$, include final partial cell). Missing good positions cost at most $`4\eta`$ per prefix; the first prefix's shortened length loses at most $`2\ell`$ after weighting. Hence
```math
h(1+|s_2|)\ \ge\ \int H_a\,d\xi-\delta,\qquad 2\ell+4(4\eta+10/m)<\delta .
```

Choose $`a=D a_2/(2i)`$, the exact mandatory-profile mean. The variance is $`D^2 V_w`$ with $`V_w=a_3/(3i)-a_2^2/(4i^2)`$. Write $`P_\pi=(355/113)^2`$. The cosine inequality gives $`\int H_a\,d\xi\ge \mathcal L(D,w):=Di(2-2P_\pi D^2V_w)`$. At $`w=1/2`$ the profile variance factor is $`V_*=37/1728`$; put $`H(D)=(2D/3)(2-2P_\pi D^2V_*)`$. We have $`\mathcal L(D,w)\ge H(D)`$ throughout this feasible region. To certify, multiply their difference by $`i/D`$, obtaining
```math
2i(i-2/3)-2P_\pi D^2\bigl(i a_3/3-a_2^2/4-(2/3)i V_*\bigr).
```
This expression is affine in $`D^2`$ at fixed $`w`$. At $`D^2=0`$ it is nonnegative. At $`D=.7`$, check its degree-four Bernstein coefficients on each $`w`$-interval $`[1/3,1/2]`$, $`[1/2,.71]`$. [Checker D](effective-47/verify_47_d.py) checks all ten are nonnegative, exactly one zero per piece at the common endpoint. This is a simple full-region shape proof using the mandatory mean, independent of the tilted derivative and polynomial identity in the asymptotic proof.

For $`\rho\ge r_0=.847`$, the old even inequality (including $`\epsilon`$) implies $`|s_2|<d_0=.575`$: at $`x=d_0`$ the quartic residual is positive at $`r_0`$, its $`x`$-derivative is positive thereafter, and the residual grows with $`\rho`$ on $`x\ge d_0`$. Thus $`P_0<Q-h\le Q-[H(D)-\delta]/(1+d_0)`$. Since $`H'(D)\le4/3<1+d_0`$, the right side increases with $`Q`$. Its finite upper bound at $`Q=47/10`$ is
```math
P_0\le 4.168770905360561\ldots<4.169 .
```
The strict displayed comparison is rational and includes the loss. Consequently in this case $`\alpha/\tau<4.169/[4(1-\eta)]<T_1:=417/400`$ with no enlargement required. Both the genuine finite $`T_1`$-partition and its improved even disk now hold.

**Improved fine density cap.** If $`\tau\ge .85`$ then $`\rho\ge .85-2\eta>.847`$, so the feedback applies. Use the preceding positivity partition with $`T_*=T_1`$, full $`\tau`$-interval $`[.85,.875]`$, and exact $`W_j`$-error $`\zeta`$. The four real test polynomials specified in the exact checker give the lower expectation
```math
\min u+T_1\tau\min f+(1-T_1\tau)\min g+(T_1-1)\tau\min h_p+\tau\omega_F(h_p)
```
for the real sum $`\operatorname{Re}\sum_j[u_js_j+f_js_j^3+(h_p)_js_j^4+(g_j-f_j-(h_p)_js_j)b_j]`$, $`b_j=\int z^j\,dB`$. Using the entire interval, [Checker B](effective-47/verify_47_b.py) adds $`+\zeta`$ to the rejected disk radius and pays $`-\tau\zeta\sum\|(h_p)_j\|_1`$ in the forcing. Both odd half planes and the even $`.6`$ bound remain rigorous. Every complex box is checked by the exact enclosure described below; a floating proposal never certifies a coefficient. All 8 covers pass with gap $`>.00678`$, 9,366 boxes, maximum depth 28. Thus $`\tau<.85`$ and $`\rho<r_1=.85+2\eta`$. This argument does not assume the improved cap in its own feedback hypothesis.

## 4. Both final density branches, with the root coupled to height

The lower feasible density bound is $`\rho\ge[T_0+(\delta+5\eta)/4]^{-4}>.79`$, since $`k\le4+D/3+\delta+5\eta`$. Use the two parameter rows
```math
(T,R,C_*,d_*)=
 (127/120,.847,4.16954,.575),\quad
 (417/400,.85+2\eta,4.16586,.56262).
```
The first applies to $`\rho<.847`$; the second to $`\rho\ge.847`$, with the newly proved upper density. In either row $`|s_2|`$ is bounded by $`L(\rho)`$, the positive root of $`x^4-(1-T\rho)x-(T-1)\rho-\epsilon=0`$; the $`T_1`$ conversion from $`\tau`$ to $`\rho`$ costs only $`5\eta<\epsilon`$. On $`[.79,R]`$, the root is in $`(.54,.65)`$; its negative implicit derivative has magnitude bounded by
```math
\frac{T(.65)-(T-1)}{4(.54)^3-1+.79T}.
```
The denominator is positive. [Checker D](effective-47/verify_47_d.py) checks this bound times $`Q_{\max}-C_*+5\eta`$ is less than one. Since $`ds/d\rho=\rho^{-5/4}\ge1`$, $`(s+5\eta)(1+L(\rho))`$ increases on the feasible density path to $`R`$. Also $`R<(4/C_*)^4`$, $`L(R)<d_*`$ by the perturbed exact root proof. Hence $`h(1+|s_2|)\le(Q-C_*+5\eta)(1+d_*)`$. It would follow that
```math
H(D)-(Q-C_*)(1+d_*)\le\delta+5\eta(1+d_*)<2\delta .
```
Yet this left side decreases with $`Q`$, since $`H'(D)\le4/3<1+d_*`$. At $`47/10`$ the two exact endpoint values exceed .00121 and .00202 respectively. They contradict the finite necessary bound. Together with the finite cubic argument and the known universal theorem at $`Q\le4`$, this proves the stated bound.


## 5. Unconditioned moments and exact checking

For the rank-$`j`$ top family, draw $`j`$ primitive indices independently and uniformly. The probability of a selected ordered word is at least $`(1-\eta)\rho`$; if $`\rho\ge R`$, thin to probability $`R(1-\eta)`$. The selected phase distribution differs from the centered uniform semicircle in each of its first four Fourier moments by at most $`3\eta`$ (the missing grid and its mesh). Thus the one-axis moments $`s_l`$ satisfy $`|s_l^j-RU_l|\le 1-R+5\eta`$, where $`U_l=(2/\pi,0,-2/(3\pi),0)_l`$. Set $`A=2R/\pi`$, $`B=1-R+10^{-7}`$, $`R=.914`$ for cubics and $`R=.907`$ for quartics. For a positive disk center $`a>B`$, each branch of the $`j`$-th root lies within $`a^{1/j}-(a-B)^{1/j}`$ of its center. This follows by summing absolute binomial coefficients after dividing by $`a`$.

Rotate by a $`j`$-th root of unity to put $`s_1`$ on the principal branch. The third moment’s branch has angle $`\pi/3`$ or $`\pi`$ in the cubic case, and $`\pi/4`$ or $`3\pi/4`$ in the quartic case after optional conjugation. The respective even moments are at most $`B^{1/j}`$. Use
```math
P(t)=-12\cos t+8\cos2t-4\cos3t+\cos4t\ge-7,\qquad
 T(t)=-7\cos t+2\cos3t-\cos4t\ge-6 .
```
With $`x=\cos t`$, the differences from the bounds factor as $`8x^2(x-1)^2`$ and $`(1-x)(8x^3-8x+5)`$, both nonnegative on $`[-1,1]`$. For branch $`\pi/3`$ use $`P`$ at $`t=\arg Z-\pi/12`$; for $`\pi/4`$ use $`P`$ at $`\arg Z-\pi/16`$; in both cases the two center cosines coincide. For branch $`\pi`$ use $`T`$ without a shift, and for $`3\pi/4`$ use $`T`$ at $`\arg Z+\pi/16`$. Center and radius comparisons with rational bounds on $`\pi`$ give upper expectations below the pointwise lower bounds in every branch, as checked in [the unconditioned-moment verifier](effective-47/verify_47_unconditioned.py). This gives the two density caps.

For Checker A, the root-center disk maximum reduces to the boundary by harmonicity on the nonzero analytic branch. At a quadrature point the proposed root $`z`$ is in the right half-plane and $`z^2`$ has positive real part. Its fourth power has verified error below $`10^{-8}`$ and positive real part, so $`z`$ is in the same sector $`[-\pi/8,\pi/8]`$ as the true branch root $`w`$. Both moduli exceed .47 by the disk’s gap from zero and the residual bound. Factoring $`z^4-w^4`$ shows the denominator has real part at least $`4(.47)^3\cos(3\pi/8)>.1`$; hence the stated $`10^{-7}`$ rounding allowance suffices. Boundary quadrature, with angular mesh at most $`2/N`$, pays the second-derivative bound divided by $`2N^2`$.

For Checker B, a moment $`b_j`$ of the failed-prefix measure satisfies $`|b_j|\le B_0`$ and $`|s_j^4-T-b_js_j|\le A_0`$ for certified interval bounds $`B_0,A_0,T`$. For any complex multiplier $`M_0`$, the contribution of $`b_j`$ with coefficient $`k_j`$ is bounded above by
```math
B_0|k_j+M_0s_j|-\operatorname{Re}\big(M_0(s_j^4-T)\big)+A_0|M_0|.
```
The computer proposes a multiplier and checks this inequality and the polynomial Taylor bounds using exact rational arithmetic across every closed rectangle. An unresolved rectangle throws an error. Checkers C and D verify the finite counting/scale inequalities, cubic scalar endpoints, Bernstein coefficients and final profile margins. Run each of the five linked Python scripts with Python 3 (standard library only).
