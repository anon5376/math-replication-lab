# Actual negative seventeen: self-contained large-aspect continuation

This is the independent large-aspect proof for the actual negative-seventeen construction only. Write e=17 throughout; we retain the symbolic e in the arithmetic so that the exact source correction is visible. First verify the coarse/fine argument at R≥8000e, then sharpen its unchanged premises to the actual seam R8224. It does not use any ideal-model interval beyond R8218. TRANSFER-FRONTIER.md handles the complementary actual circular prices.

Write $\zeta=A/s,\ \alpha=sB,\ \beta=w,\ \lambda=\beta/\alpha$. The proved circular join in TRANSFER-FRONTIER.md covers $\lambda\ge32/\zeta$ at these aspects (and the stated proof only requires that part of the join). We therefore only need $\lambda<32/\zeta,\ \beta<\alpha,\ s>\zeta/4$, the width lower bound following from $w>8B$. We have $\zeta\ge R-e\ge7999e$, hence $s>100e$. The literal source phases are K,P,Q with weights 2,3,3, and actual origins $f+iu+ka$, $i=0,1,\ k=0,1,2,3$. Their price error after dropping the shift from $(\ell_f+k)a$ is in $[-2x,u]$, so their absolute prices are in $[-2x,5a+u]$. This is only a proof for the physical construction; no general embedding-dimension-five result is assumed.

## True coarse/fine comparison

Write $r=qs+t$, $0\le t<s$. For the genuine origin labels $j=3k+6i+c_f$, $\mu=(R-1)j/3+2i$, the raw physical residue is $R'=(\mu s+c)/4$, with $c=\gamma_f-2(e-1)i-ek$ and
$$
(c_f)=(0,2,4,1,-1),\qquad
(\gamma_f)=\big(0,(4n-2e)/3,(8n-4e)/3,(8n-e)/3,(e+4n)/3\big).
$$
Writing $v=r-R'+UA=ps+t'$ with $0\le v<A$ gives $|U|\le2$, since the literal raw positions are in $[-x,2A)$. The fine displacement $\delta=-eU-c/4$ obeys $|\delta|\le D=4e+2$. The coarse difference is exact:
$$
p\equiv q-jR/12+E_c\pmod R,\qquad
E_c=(j-6i)/12+(t-t')/s+\delta/s,\qquad |E_c|<3 .
$$
Here $|j-6i|\le13$ and $s>100e$. Fine coordinate $t'$ is $t-\mu s/4+\delta$ on its circle.

For the pure B/first forward-winding choice, before the origin's actual start price a real route has cost at most $d_0(p)+t'B+eB$, where $d_0(q)=\min(\alpha[q]_R,\beta[-q]_R)$. This follows from the exact first-wind count $N_1=R-p-\lfloor(t'+e)/s\rfloor$ and filler $(t'+e)\bmod s$. For a head with $s-t'\ge e$, pure B and winds that do not cross the first fine seam cost at least $d_0(p)+t'B$. At or after its first seam the real ray count is at least $R(s-t')/e-R$; indeed the first seam is $z=\lceil(s-t')/e\rceil$, its floor is 1 and $p\le R-1$, and $N_z$ increases afterwards since $s\ge e$.

## Paired ideal heights and mean

Set $C=R/12,V=\alpha/4,\Omega=C\alpha\beta/(\alpha+\beta)$, $\theta=\alpha/(\alpha+\beta)$. The actual leading coarse centers are $j_0C$ modulo $R$ for $j_0=0,\dots,11$. At each center the two true fine origins are opposite quarters of one parity because $(R-1)/3$ is odd and the two labels exchange $i$. The two parity charges differ by $V$, with the smaller fine charge uniform on $[0,V]$ in the ideal mean. Thus after subtracting that charge, the twelve coarse centers have alternating charges $0,V$. If $V\ge C\beta$, the high centers are dominated by a matching low center in the slow direction and the remaining centers are spaced $2C$. If $V<C\beta$, both centers are active and the adjacent tents have apices $\Omega+\alpha V/(\alpha+\beta)$ and $\Omega+\beta V/(\alpha+\beta)$. Integrating the slopes of the two tents gives
$$
(H,\mu)=
\begin{cases}
(2\Omega+V,\ \Omega+V/2),&V\ge C\beta,\\
(\Omega+(1+\theta)V,\ \Omega/2+V-V^2/(2C(\alpha+\beta))),&V<C\beta .
\end{cases}
$$
Here $H$ is the suitable right-limit fine head in any group, $\mu$ the common integral mean. In both cases $32H-40\mu\ge(R/2)\beta+8V$ and $H\le2C\beta+V$; use $\Omega\ge C\beta/2,\theta\ge1/2$. For the lower head take fine phase $s/4^-$, where the even coarse centers have lower fine charge and the higher apex follows center 0. Its coarse coordinate is $q_*=(C\beta+V)/(\alpha+\beta)$ when $V<C\beta$, and $q_*=2C\beta/(\alpha+\beta)$ otherwise. In either case $q_*<6$ since $\lambda<32/\zeta$ and $R/\zeta\le R/(R-e)$.

## True mean transfer, with compatible rather than independently charged origins

For fixed integer $q$, compare the ideal at fine $t-D\bmod s$ to the actual at $t$. From the same ideal-selected true origin, fine price advances by at most $2DB$, and the actual first wind adds at most $eB$. The lower fine parity always has a slow protected fallback: choose its center in the required slow direction at distance in $[4,2C+4]$ (centers of that fine parity are spaced $2C$); its actual coarse cost is at most $(2C+7)\beta$. This fallback preserves the **same low fine charge**, not a different incompatible one.

There are at most 108 bad integers $q$ within distance 4 of any coarse center. They incur at most $(2C+7)\beta$ over ideal (subtract the common lower fine charge), contributing $108(2C+7)\beta/\zeta<26\beta$. At a good integer a selected slow branch changes by at most $3\beta$, since it cannot cross a coarse center. A selected fast branch is within directed distance $2C\beta/\alpha$ of a center: the ideal winner cannot cost more than the ideal low-fine slow fallback, whose coarse cost is at most $2C\beta$. Thus there are at most $12(2C\beta/\alpha+1)$ eligible coarse integers at any fine coordinate. Clipping the fast excess to $\min(3\alpha,(2C+7)\beta)$ contributes at most
$$
\frac{6R+12(2C+7)}{\zeta}\,\beta<9\beta .
$$
The full unweighted ideal integer mean before deleting $e$ samples is at most $\mu+8\beta+B$. For the coarse coordinate, inside a C-gap its winning forward and backward intercepts are fixed (the two parity charges are fixed), so it is a two-slope tent and its variation is bounded by $4C\beta$. Summing over 12 gaps gives coarse Riemann error at most $4\beta$; $8\beta$ is conservative. For fine sampling, the minimum over actual leading centers is piecewise slope $B$ with downward jumps, hence comparison with the preceding unit box gives error at most $B$. Extending from $A$ to $Rs$ sample pairs before dividing by $A$ adds at most another $\beta+B$, since $e/s<1/100,\ \zeta\ge R/2$, and the ideal mean is at most $2C\beta+V$. Fine shifting permutes the full fine row and introduces no further count. Including the real start price at most $5a+u=(5/4)\beta+u$, the reduced mean is safely at most
$$
\mu+60\beta+(2D+e+3)B+u.
$$

## Literal source head and margin

Choose the actual residue $r=q s+t$ with
$$
q=\lceil q_*\rceil+4,\qquad t=\lfloor s/4\rfloor-b,\qquad
b=D+e+\lceil eH/(R\beta)\rceil.
$$
We have $b+D+1\le(55/6)e+6+es/(32R)<s/4$, using $H\le R\beta/6+V,\ \beta>8B,\ s>100e,\ R\ge8000e$. Hence every actual fine coordinate remains in the same directed quarter-side as its ideal limit; retreat is at most $b+D+1$, and its right clearance satisfies $s-t'\ge e+eH/(R\beta)$. Every true after-seam wind therefore costs at least $H$ before the start. For the pure B and pre-seam words, $q-q_*+E_c$ lies between 1 and 8. At all leading centers this causes no forward branch to move backwards or cross its wrap, since $q_*+8<C$; backward price loses at most $8\beta$. Thus the physical reduced Q head is at least $H-8\beta-(b+D+1)B-2x$.

Using original phase 7 and the actual mean across all eight phases yields
$$
W\ge(R/2-2656)\beta+(8-4e/R)V-((1960/3)e+520)B+(21a+3)/2.
$$
Here $64x+40u+12A<48B$ and the source identity is $W=4H_S-5\bar V_S-3(8A-1)/2$. For $R\ge8000e$ and $\beta>8B$, the first positive term alone exceeds the entire displayed B subtraction, so positivity is strict. Combined with the complementary wider physical price theorem, this proves every physical width and price for such aspects. No finite compressed or literal mean calculation on huge source graphs is a proof dependency.



# Exact affine tightening for the seventeen seam

The same physical paired coarse/fine proof closes all widths and prices in this chart whenever
$$
R\ge 5443+\left\lceil\frac{490e}{3}\right\rceil .
$$
This replaces its conservative 8000e threshold in the theorem only, not any previously frozen exact counts. The conditions and conclusions concern the genuine negative odd-offset rank-five construction, not all source semigroups.

Check all uses of the earlier constants as follows. Here $\zeta=A/s\ge R-e\ge5443+487e/3$, hence $R/\zeta\le490/487$. In the only still-needed price regime $\lambda=w/(sB)<32/\zeta$, $w>8B$ gives $s>\zeta/4>1360+40e$. Thus $D/s=(4e+2)/s<1/10$, $|E_c|<3$, $s\ge e$, and $q_*<6$ with $q_*+8<R/12$. The two normalized coarse-count losses $108(R/6+7)/\zeta$ and $(8R+84)/\zeta$ are still below 26 and 9. The normalized ideal deletion term is still at most $\beta+B$: explicitly, $(e/A)(2(R/12)\beta+\alpha/4+8\beta+B)$, with $e/s<1/40,\ R/\zeta\le490/487,\ e/\zeta\le3/487$. Fine clearance follows from
$$
(1/4-e/(32R))\,s > (1/4-1/5000)(1360+40e)>(55/6)e+6,
$$
so the same literal probe protects all later winds. The true source mean and height bounds thus remain unchanged.

Finally $8(R/2-2656)\ge524+(1960/3)e$, whereas the same final physical B subtraction is $520+(1960/3)e$. As $\beta>8B$, the main coarse lower contribution alone strictly wins. The complementary actual circular theorem proved in TRANSFER-FRONTIER.md applies for this source, since $\zeta\ge494$, with no upper width constraint. No ideal table beyond R5122, or brute-force scan of the new region, enters this result.


For the actual e=17 chart this applies at R≥8224. A full original graph and all physical period winds are checked at R208,s683,T0. At and above the actual large-aspect seam, R8224,s4515,T0 and R8230,s4513,T2 have separately verified whole-period local heads 31167520445813 and 32808238558009; these do not claim a full original graph at those very large moduli.
