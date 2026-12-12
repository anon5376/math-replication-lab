# Wilf's inequality through conductor ratio 9/2 for sufficiently large embedding dimension

**Theorem.** There is an integer $`E`$ such that every numerical semigroup with embedding dimension $`e\ge E`$, multiplicity $`m`$, and conductor $`c\le 9m/2`$ satisfies Wilf's inequality $`en\ge c`$, where $`n=|S\cap[0,c)|`$. This extends the [conductor ratio 4.35 proof](BOUNDED_CONDUCTOR_DEPTH.md). It neither gives a value of $`E`$ nor settles general Wilf. The only computational companion checks explicitly listed rational inequalities.

## Reduction and notation

Use the Apéry representatives, coherent words, and notation of the [earlier proof](BOUNDED_CONDUCTOR_DEPTH.md). Its established large-dimension range $`c\le 87m/20`$ leaves only $`87m/20<c\le 9m/2`$. If this strip admitted counterexamples of arbitrarily large embedding dimension, choose a sequence with $`e\to\infty`$ and $`Q=c/m\to q\in[87/20,9/2]`$; put $`d=e-1`$.

The rank reduction in Sections 1–2 of the earlier proof depends on $`Q<5`$ (degree at most five) and $`q<5`$ (rank five cannot pay its first shadow). The rank-one carry argument and rank-two semicircle obstruction there do not use the old upper cutoff. Hence almost all of the $`m`$ Apéry words form a family $`F`$ of squarefree top words of a single rank $`r=3`$ or $`4`$, with distinct weights on the mesh-$`1/m`$ grid of offsets $`u=w/m-Q`$. Pass to a subsequence with $`m/\binom dr\to\rho\in(0,1]`$. The semicircle moment argument and the actual seed-ball argument of Sections 2–3 apply unchanged at $`q\le9/2`$. In particular the limiting density bounds are $`.914`$ (rank three) and $`.907`$ (rank four). The seed threshold $`t`$ has $`r-1\le t\le(r-1)q/r`$. Up to arbitrarily small margins and $`o(m)`$ exceptions, every immediate parent weighs at least $`t`$ in units of $`m`$, some generator weighs at least $`q-t`$, and every generator weighs at most $`q-t+u`$. A deletion is tall when the parent has two or more translates below $`c`$, namely when the deleted cost exceeds $`1+u`$.

The cubic proof in Section 5 of the earlier proof also applies in this larger strip. In the clipped case its $`k\le q-1`$ gives $`k\le7/2`$; in the other case $`k\le(q+9)/4<7/2`$. Its cutoff $`C_0=(q+2k-9)/3`$ may now equal one, which is allowed because it is used only at strict offsets $`u<C_0`$. The derivative and endpoint checks in that section already use $`k\le7/2`$ and an upper endpoint of $`q=5`$ in the only branch with positive slope in $`q`$. Thus it excludes the cubic case. We now work at rank four.

## Tall parents and early offsets

Put

```math
 k=4\rho^{-1/4},\qquad s=q-k,\qquad
 b=(q-4)/3,\qquad \theta=q-t-1,\qquad z=\max(b,\theta),
```

where $`t`$ is the first cubic-size residue-ball threshold established above, and write $`P=\partial F`$ for the genuine triple parents. The limiting good quartics have all immediate parent costs $`\ge t`$ and at least one generator cost $`\ge q-t`$; all generators in a good quartic at offset $`v=w/m-q`$ cost at most $`q-t+v`$. If at most $`j`$ deletions are tall (the parent has a second left translate), the total cost is at most $`j(q-t+v)+(4-j)(1+v)`$. Comparing with $`q+v`$ gives $`v\ge b-j\theta/3`$. Together with the seed's tall high primitive until $`\theta`$, the limiting tall incidence within the first $`z`$ top offsets is at least

```math
 I=z+\sum_{j=1}^3(b-j\theta/3)_+
 \ \ge \ \max(2b,\ b+2z/3).
```

The proof uses strict cutoff margins before taking limits. If $`g=\lim e|G|/m`$ for the tall triple parents $`G\subseteq P`$, then $`I\le g\le s`$. More generally, writing $`P_0=\lim e|P|/m`$, first and second translates give $`P_0+g\le q`$, so

```math
 P_0\le q-2b=(q+8)/3.
```

## Condition the phase error on the actual parent

Use four iid uniform generator indices, normalizing their phases as in the ordinary quartic semicircle proof. Let $`s_j=\mathbb E Z^j`$ for the limiting single-axis phase, and $`U_j`$ the semicircle moment. The event $`A`$ that the first three indices are a distinct genuine triple from $`P`$ has limiting probability

```math
 \alpha=\lim 3!|P|/d^3 = (\rho/4) P_0
 \le \rho(q+8)/12 .
```

The event $`F^{\rm ord}`$ of an ordering of an actual selected quartet is contained in $`A`$ and has probability tending to $`\rho`$. In the complement of $`A`$ the first three phases are arbitrary, but the fourth is still independent. Thus, by decomposing only the discarded terms into $`A^c`$ and $`A\setminus F^{\rm ord}`$,

```math
 |s_j^4-\rho U_j|
 \le (1-\alpha)|s_j|+\alpha-\rho.
 \tag{A}
```

This conclusion is about the true ordered parent, not about a formal triple sum in a low cost interval. It does not assume independence conditioned on the selected family, or a distribution for the unsuccessful inside-parent choices.

Here is one exact consequence of (A). Let $`Q_*=9/2`$, $`c_*=(Q_*+8)/12`$ and $`R=883/1000`$. Suppose $`q\le Q_*`$ and $`\rho\ge R`$. The already established ordinary quartic moment bound gives $`\rho<R_0=.907`$, so $`\rho c_*<1`$. Hence

```math
 |s_j^4-\rho U_j|
 \le \rho(c_*-1)+(1-\rho c_*)|s_j|.
```

For odd $`j=1,3`$, the original unconditioned bound gives $`|s_j|^4\le1-\rho+\rho|U_j|\le1-R+R|U_j|`$. Use rational upper bounds $`V_1=.90781,V_3=.74279`$. For fixed $`V_j`$ the displayed upper bound decreases with $`\rho`$, so the odd radii are at most $`B_j=R(c_*-1)+(1-Rc_*)V_j`$. The actual centers are based on $`A=2\rho/\pi`$; bound their root centers using $`A\le2R_0/\pi`$ and bound the inner radii using $`A\ge2R/\pi`$. For even moments, if $`x=|s_j|\ge D=.53078`$, the same decrease in $`\rho`$ gives $`x^4\le R(c_*-1)+(1-Rc_*)x`$; the left minus right is positive at $`D`$ and increasing afterward. Thus both even moments have modulus $`<D`$.

Use the two shifted trigonometric witnesses from Section 2 of the earlier proof, at angles $`\pm\pi/16`$. Checkable constants now are

```math
 c_1<.872,\quad c_3<.663,\quad
 l_1>.82017,\quad l_3>.54923,\quad
 \cos(\pi/16)>.98078 .
```

Here $`l_1^4=A-B_1`$ and $`l_3^4=A/3-B_3`$, with the safe upper radii just defined. The upper expectations of $`\mathcal P,\mathcal T`$ are at most $`-87623131/12500000<-7`$ and $`-30830327/5000000<-6`$, respectively. The companion checks the fourth powers and the even-moment derivative. Therefore

```math
 \rho<.883,\qquad k> C=4.12638
 \quad(q\le9/2). \tag{B}
```

This is a separate structural gain, not merely a smaller rational choice in the old moment proof: discarded quartets failing the first three-letter projection pay the factor $`|s_j|`$.

## Average the variance bounds over all tall parents

Let $`U=1/\rho`$. Write $`I_0=\max(2b,b+2z/3)`$, $`z_0=3b/2`$, and $`I=I_0`$ in the rest of this section (using only the lower incidence bound rather than the exact count). Define $`F_0(x)=x^2/2-x^3/3`$ for $`0\le x\le1`$, the integral of $`x(1-x)`$. A lower bound for the **weighted** tall incidence demand, using weight $`f(v/z)=(v/z)(1-v/z)`$ for a top offset $`v<z`$, is

```math
 J=
 \begin{cases}
 z(17/81), & z\le z_0,\\
 z[1/6+F_0(b/z-1/3)], & z\ge z_0.
 \end{cases}
```

Indeed at least one tall deletion is available over the entire first $`z`$ of the grid and at least two before $`b-\theta/3\ge b-z/3`$. When $`z\le z_0`$ the second cutoff is at least $`z/3`$, and $`1/6+F_0(1/3)=17/81`$. When $`z\ge z_0`$, the lower normalized length is $`b/z-1/3\in[0,1/3]`$ since $`z\le q-4=3b`$. Actual good incidences give this weighted lower bound by Riemann sums, using the continuous nonnegative weight and ignoring a vanishing margin.

### Jensen for the entire family of tall parent windows

For each actual tall parent $`B`$ of normalized weight $`w_B`$, let $`I_B=[Q-w_B,Q-w_B+z]`$ be its generator interval for early offsets. A successful extension into $`0\le u\le z`$ has its generator in this interval at relative location exactly $`u/z`$. All lower bounds on early incidences are obtained first on compact subintervals of the stated strict ranges and then by letting the offset margins tend to zero. Denote by $`p_B`$ the primitive mass in this interval and by $`\delta_B`$ the unnormalized primitive expectation of $`x(1-x)`$ on it, where $`x`$ is normalized from its left endpoint by width $`z`$. Counting ordered quartic tuples for **each** interval gives a lower selected all-inside mass $`[1-U(1-p_B^4)]_+`$ in units of $`m`$. The conditional primitive $`X`$ in the interval has $`\mathbb E[X(1-X)]=\delta_B/p_B`$. The centered second moment alone therefore implies

```math
 \delta_B\le\Delta(p_B),\qquad
 \Delta(p)=\frac p4-
 \frac{[U p^4-(U-1)]_+^3}{48U p^3 z^2},\qquad \Delta(0)=0.
 \tag{D}
```

To justify (D) uniformly, before taking limits fix one actual parent window, set $`U_e=e^4/(24m)`$ and let $`p`$ be its actual fraction of axes. The distinct normalized sums of the selected all-inside quartics carry mass $`\sigma_e`$ in units of $`m`$ and are dominated by $`U_e p^4`$ times the law of four independent conditional axes: each distinct selected word accounts for its 24 orderings in the ambient law, whose exact normalization uses $`d^4\le e^4`$. At most $`U_e(1-p^4)m`$ selected words can use an axis outside, so $`\sigma_e\ge1-o(1)-U_e(1-p^4)`$ with the same error for every parent. Smooth each selected sum on its centered cell of width $`1/m`$. The density is at most one. About the ambient mean the smoothed second moment is at least $`\sigma_e^3/12`$, since a centered interval minimizes it among densities bounded by one; smoothing adds exactly $`\sigma_e/(12m^2)`$. The unsmoothed upper bound is $`4U_e p^4 z^2\operatorname{Var}(X)`$ with $`\operatorname{Var}(X)\le1/4-\delta_B/p`$. If $`1-U_e(1-p^4)\le0`$, use $`\delta_B\le p/4`$. Otherwise $`p>1/2`$ for all sufficiently large sequence members because $`\rho<.883`$ and $`U_e\to1/\rho`$. The errors after dividing by $`48U_e p^3z^2`$ are then $`o(1)`$ uniformly, since $`z\ge b>0`$ in this strip. The functions $`\Delta`$ for the finite $`U_e`$ converge uniformly to the displayed $`\Delta`$ by the same lower bound on $`p`$ wherever the subtracted term is positive. This establishes the uniform comparison without any assumption about weak limits at moving interval endpoints.

The function $`\Delta`$ is concave on $`[0,1]`$. For $`a=U-1>0`$, the second derivative of $`(Up^4-a)^3/p^3`$ above its positive cutoff is

```math
 12p^{-5}(Up^4-a)\bigl(6(Up^4)^2+aUp^4+a^2\bigr)\ge0.
```

The term and its first derivative vanish at the cutoff, so the zero extension remains convex. Average over tall parents and take limits. Actual unweighted and weighted early incidences give $`\bar p\ge I/g`$ and $`\bar\delta\ge J/g`$, respectively, because every successful axis in a parent’s window contributes its own normalized $`f(v/z)`$. The average all-axis mass bounds these counts from above. Jensen thus yields

```math
 \frac Jg\le \bar\delta\le\Delta(\bar p),\qquad
 \bar p\ge I/g\ge I/s.
```

For $`p\ge I/s`$ write $`\sigma(p)=1-U(1-p^4)`$. In the parameter range below it is positive, and the derivative of the subtracted term in (D) is at least $`3\sigma(p)^2/(16z^2)`$. In fact differentiating it gives $`\sigma(p)^2(3Up^4+U-1)/(16Up^4z^2)`$. Our bounds imply this exceeds $`1/4`$, so $`\Delta`$ decreases on that range. Since $`g\le s`$, we conclude $`J/s\le\Delta(I/s)`$. Writing

```math
 M=(I/s)^4,\quad \sigma=1-U(1-M),\quad
 R(z)=z^2(1-4J/I),
```

this becomes the new obstruction

```math
 \Phi:=\sigma^3/12-UM R(z)\le0 .
 \tag{E}
```

Unlike the earlier one-window criterion, (E) captures the positive demand for interior mass across the entire family of true tall parent intervals.

### Exact reduction of (E)

Since $`I\ge 2b`$ and $`I\le g\le s=q-k`$, we have $`k\le(q+8)/3`$ and $`q>3C-8`$. In the remaining range $`q\le9/2`$, independent rational bounds are

```math
 s<.374,\quad b\le z<.311,\quad
 M>.633,\quad U\le(25/24)^4,\quad
 \sigma\ge1-(25/24)^4(1-.633).
```

For example $`M\ge(2(q-4)/(3(q-C)))^4`$, whose minimum is at $`q=9/2`$. These bounds certify $`3\sigma^2>4z^2`$, as required in (D).

When $`z\le z_0`$, $`I=2b`$, and $`R'(z)=2z(1-6(17/81)z/I)>0`$ because $`z/I\le3/4`$. At $`z=z_0`$ the factor $`R(z)/z^2`$ equals $`10/27`$. When $`z\ge z_0`$, put $`r=z/I\in[3/4,1]`$. The factor is

```math
 B(r)=9-4r-6/r+4/(3r^2).
```

It is concave there; its tangent at $`5/6`$ gives $`B<2/5`$ and $`B'\le B'(3/4)=28/81`$. Therefore $`R(z)<1/25`$ throughout both branches and, in the second branch,

```math
 R'(z)=z[2B+r(1-2r/3)B']\le z\left[\frac45+\frac38\frac{28}{81}\right].
```

Now for fixed $`q,z`$, increasing $`k`$ increases $`\Phi`$. Indeed $`\Phi_k=(\sigma^2/4-R)\sigma_k'-U_k' R`$, where $`\sigma_k'=4U[M/s-(1-M)/k]`$. The displayed uniform scalar bounds give a strict positive lower bound. Replace $`k`$ by $`C`$. At fixed $`q,k=C`$, $`\Phi`$ decreases on $`z\le z_0`$ since $`M`$ is constant and $`R`$ is increasing. It increases on $`z\ge z_0`$ because $`\sigma_z'=(8/3)UM/I`$, so

```math
 \Phi_z\ \ge\
 UM\left[\frac{8}{3I}\bigl(\sigma^2/4-(2/5)z^2\bigr)
       -z\left(\frac45+\frac38\frac{28}{81}\right)\right]>0 .
```

The worst lower bound on $`\sigma^2/4-(2/5)z^2`$ is greater than .04194; the needed upper bound on $`(3/8)(4/5+(3/8)(28/81))Iz`$ is below .04055. Their exact inequalities are in the verifier. Thus use $`z=z_0`$.

Finally at $`k=C,z=z_0(q)`$, increasing $`q`$ decreases $`M`$ and increases $`R=(10/27)z_0^2`$. Since $`\Phi_M=U(\sigma^2/4-R)>0`$ and $`\Phi_R=-UM<0`$, use $`q=9/2`$. The exact endpoint value of $`\Phi`$ is **positive** (approximately .0000759439125). This contradicts (E).

Thus no escaping negative sequence exists in the closed limit strip. The earlier range and this strip give the theorem. The proof deals only with large embedding dimension and makes no conclusion for the dimensions it leaves out.

## Exact arithmetic

Run `python3 verify_nine_halves.py` from this directory for the rational endpoint, root-disk, and derivative bounds. The earlier linked proof contains the separate exact checks for the reused lower-depth reduction. No numerical semigroups are enumerated.
