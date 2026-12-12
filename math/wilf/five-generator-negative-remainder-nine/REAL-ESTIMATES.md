# Averaged physical B filler lowers the circular short-width threshold

This is a separate strengthening of the actual circular-gap theorem; it does not alter the frozen negative-seven analytic packet. In the literal negative-odd construction, for every $3\le s\le183$ the following are sufficient:
 
| Actual phase-price range | Any $n\in\{2,3,4\}$ | $n=2$ only |
|---|---:|---:|
| $w<4sB$ | $A/s\ge680$ | $A/s\ge660$ |
| $w<8sB$ | $A/s\ge840$ | $A/s\ge825$ |

In particular the smaller range includes every literal negative-seven $R\ge664$, and the extended range includes every literal negative-seven $R\ge832$. Higher offsets are covered using $A/s$, not $R$ alone. This is a sufficient test for a short moderate price, not a claim about the omitted heavy or wide regimes. It remains valid when $s<e$, because the lower bound includes every possible physical wind.

Retain the genuine source, 24 true origins, 12-start subset at $i=0$, and ordered physical circular gaps. Write $V=(A-s)/12,\ D=2s+2n/3+1/2,\ E=D+11s/12,\ U=Bw/(sB+w),\ M=\max(B,w/s)$. The all-start largest gap has length at least $V-D$, while the subset's true circular gaps $g_1,\ldots,g_{12}$ have $\sum g_j=A$ and $\sum (g_j-A/12)^2\le12E^2$. These follow from the actual start formula $R'=jV+i(s+1)/2+d_f/12$ with $j=3k+6i+c_f,\ (c_f)=(0,2,4,1,-1),\ (d_f)=(0,4n,8n,8n,4n)$; modulo twelve the real positions have one cluster per $j$, and every offset after adjusting the true A-circle lies in $[-s,s+2n/3+1/2]$. The assumed thresholds give $V>D$.

### Track the actual filler and its exact mean, not a worst allowance per source residue

For the continuous physical envelope use the two slopes $B,w/s$, with zero-wind directed distance from the left and positive-wind directed distance from the right. At an integer physical location in the backward part of a 12-subset gap, select the true first wind toward that actual right endpoint. Its additional cost over the backward continuous line is **exactly** $b(B+w/s)$, where $b\in[0,s)$ is the real B filler: $Ns=A-v+b$. The chosen backward positions of each gap form one interval of consecutive integers, lifted through the periodic seam if needed, and $b$ runs through consecutive residues modulo $s$. An interval of $\ell$ such positions has filler sum at most $\ell(s-1)/2+s^2/8$. Indeed every complete period has exact mean $(s-1)/2$, and a remainder of length $k$ has excess at most $k(s-k)/2$. Over at most 12 runs and at most $A$ chosen positions, the mean excess is at most
$$
(B+w/s)\left[(s-1)/2+3s^2/(2A)\right].
$$
The bound counts a real route at each position. It neither treats overlapping residues as independent nor assumes the first wind is a minimizer.

The lower physical head takes **all** 24 origins and every possible wind, as before: for any $z\ge1$, $Nw+bB\ge (A-v)w/s$, whereas $z\le0$ costs at least $vB$. Nearest-integer sampling of a real cusp loses at most $M/2$ by the exact periodic Lipschitz constant $M$; centered unit-box sampling of the mean loses at most $M/4$ since the integral of distance to the center in one unit interval is $1/4$. The selected 12 starts have $i=0$, so their actual prices are at most $5a$, with no unnecessary $u$ charge. All 24 original starts cost at least $-x$.

The resulting original Wilf lower bound is
$$
W\ge AU-32U(s/12+D)-240UE^2/A
    -20(sB+w)((s-1)A+3s^2)/(sA)-50w-26M-32x-12A+(21a+3)/2.
$$
This inequality uses the true original phase-seven head and all eight true phase means.

### Signs and exact endpoints

Set $\lambda=w/(sB)>8/s,\ \zeta=A/s$. The normalized real price loss after dividing by $sU$ is bounded by
$$
(20+60/\zeta)(\lambda+2+1/\lambda)+50(1+\lambda).
$$
It is convex in $\lambda$. For $\zeta\ge660$, this is below 554 on $[8/183,1]$, 376 on $[1,4]$, and 654 on $[1,8]$ by evaluating the rational endpoints with coefficient $20+60/660=221/11$. The normalized $26M+32x+12A$ loss is below $77/6$ for $\lambda\le1$, $134/3$ for $1\le\lambda\le4$, and $238/3$ for $1\le\lambda\le8$, using $32x+12A<2B$. Finally the geometric losses contribute $32(1/12+D/s)+240(E/s)^2/\zeta$. Their first term is at most $776/9$ for $n=2$, and $904/9$ uniformly. The variance term is below 5 for $n=2,\zeta\ge660$; below 4 for $n=2,\zeta\ge825$; below 6 for all $n,\zeta\ge680$; and below 5 for all $n,\zeta\ge840$. In each row the pertinent sum is strictly below the required $\zeta$. This proves the claimed positivity without numerical coverage premises.



# Asymmetric physical heavy offsets and all-price short-width closure

For the actual negative odd source with normalized $A=Rs-e$, $n\in\{2,3,4\}$, $s$ odd, and the established literal generator/modulus/primitive hypotheses, the following two strict sufficient heavy criteria are analytic:
$$
A/s\ge110,\qquad
\begin{cases}
w\ge4sB,\quad A>252s+144n+564;\ \text{or}\\
w\ge8sB,\quad A>126s+72n+282 .
\end{cases}
$$
Together with the independent averaged physical B-filler theorem, this proves **all prices** for every actual $s\le183,\ A/s\ge700$, and improves $700$ to $660$ whenever $n=2$. For negative seven it gives every actual $R\ge664,\ s\le183$, without any direct replay premise. The statement is not a claim for all larger widths or every ratio-five source.

## Actual asymmetric displacements, not a symmetric coarse allowance

In each physical phase the starts are the 24 actual $f+iu+ka$, with $f$ one of the literal $K,P,Q$ triples, $i=0,1$, $k=0,1,2,3$. Their price is $(\ell_f+k)a+iu-dx$ for the actual integer $f=\ell_f a-dx$, so the price error from the ideal $(\ell_f+k)a$ is between $-2x$ and $u$. Retain $c_f=(0,2,4,1,-1)$, $d_f=(0,4n,8n,8n,4n)$ for the five starts $0,h,2h,p,-x$, and $j=3k+6i+c_f$. The raw physical position is $R'=j(A-s)/12+i(s+1)/2+d_f/12$. If $j=j_0+12\ell$ with $0\le j_0<12$, its normalized displacement from $j_0A/12$ is
$$
\delta=-j_0s/12+i(s+1)/2+d_f/12-\ell s,\qquad -13s/12\le\delta\le s/12+2n/3+1/2 .
$$
This sharper joint bound uses the actual correlated labels. For $i=0$, the only end spills are $j=-1$ and $j=13$; at most $11s/12$ is lost for interior labels, and the extreme $j=13$ has displacement $-13s/12+2n/3$. For $i=1,\ell=0$, $j_0\ge5$; for $i=1,\ell=1$, $j_0\le7$. The upper and lower inequalities follow immediately. Denote the resulting span by $\Delta=7s/6+2n/3+1/2$.

## Real forward ideal, and true protection against all later winds

Put $D_0=AB/12,\ \lambda_0=a/D_0,\ \gamma=w/(sB)$. The forward ideal origin multipliers of $a$ in the twelve slots repeat $ (0,3,1,1,2,2),(0,1,1,1,2,2),(0,1,1,1,2,0)$ respectively for $K,P,Q$, by keeping the least of the genuine 24 ideal start weights at each slot. Evaluating the price offered by each slot’s own origin gives original mean at most $4D_0+12.5a$ (weights $2,3,3$, physical phase contribution $3.5a$). The Q right head after slot four is
$$
H_Q=D_0+\min(2a,a+D_0).
$$
The old gap $a<(n+x)B+2x$ and $A/s\ge110$ give $\lambda_0<2$; on this domain no earlier slot beats those two leading candidates. The ideal lower score using the real phase 7 is $32H_Q-20D_0-34.5a$.

For the mean, compare from the same ideal origin at $r-\delta_{\max}$. Moving to the actual residue advances between $0$ and $\Delta$, and forward price has slope $B$ with downward jumps at origin wraps. Each selected real forward word therefore gives at most the corresponding ideal price plus $\Delta B+u$. For the period-$A$ forward ideal, shifted integer sampling adds at most $B$: for $y\in[r-1,r]$ the value at $r$ is no greater than the value at $y$ plus $B$. Original mean grows at most $8[(\Delta+1)B+u]$.

For the head let $g=\lceil sH_Q/w\rceil$ and take the literal physical residue
$$
r=\left\lfloor5A/12+\delta_{\min}-g\right\rfloor.
$$
Since $H_Q\le D_0+2a$, $\gamma\ge4$ gives $g\le A/48+s/2+1$. Therefore $g+\Delta+1\le A/48+5s/3+2n/3+5/2<A/12$ using $A/s\ge110$ even for $s=1$. The same forward side of every leading slot is preserved; the actual forward reduced head is at least $H_Q-(\Delta+g+1)B-2x$. For every original start, forward-normalized distance $v$ has $A-v\ge g$. For any true positive wind $z$, the literal $b=v+Ns-zA\ge0$ implies $N\ge(A-v)/s\ge g/s$. Thus it costs at least $H_Q$ before start price and cannot spoil this lower bound. The proof needs no small-width $\lceil e/s\rceil$ correction or truncated wind assumption.

The resulting source margin is at least ideal score minus $32H_Q/\gamma$ and
$$
L=(72\Delta+104)B+64x+40u+12A-\tfrac32 < (84s+48n+188)B.
$$
The ideal score less $32H_Q/\gamma$ is at least $(12-32/\gamma)D_0$: for $\lambda_0\le1$ the excess is $(29.5-64/\gamma)\lambda_0D_0\ge0$; for $1\le\lambda_0<2$ the excess is at least $(27-96/\gamma)D_0>0$. This is at least $AB/3$ when $\gamma\ge4$, and $2AB/3$ when $\gamma\ge8$, yielding the two displayed exact thresholds. For $s\ge3$, the first one needs $A/s>632$ in the general class, or $>536$ at $n=2$. For $s=1$, $\gamma>8$ automatically, so the second needs $A>696$, or $>552$ at $n=2$. Combining with the corresponding moderate analytic ranges gives the all-price statement.



# Wider actual price extension of the averaged circular estimate

In the physical negative odd source, write $\zeta=A/s,\ \lambda=w/(sB)$. Combine the proved averaged physical B-filler inequality and asymmetric heavy inequality. For any width (no fixed upper bound on $s$), if $\zeta\ge700$ (or $\zeta\ge660$ when $n=2$), then every physical price satisfying
$$
\lambda\ge \min(8/183,\ 32/\zeta)
$$
has strict Wilf. In particular **all prices** hold if $s\le183$ or $A\ge4s^2$, because $w>8B$. This is a genuine widening beyond short widths, not an all-width claim.

For $\lambda\ge4$ the exact asymmetric heavy theorem already applies, including $s=1$ with $\lambda>8$. For $1\le\lambda<4$, the previously proved normalized mean, head and origin charges used only $s\ge3$, not $s\le183$. For $\lambda\le1$, the old width cap was used only to lower bound $\lambda>8/183$; the identical convex endpoint comparison therefore proves this part whenever that lower bound holds explicitly. Otherwise, assume $\lambda\ge32/\zeta$. The normalized actual B-filler and start-price loss is at most
$$
(20+60/\zeta)(\lambda+2+1/\lambda)+50(1+\lambda).
$$
Convexity on $[32/\zeta,1]$ and $20+60/\zeta<21$ bound it above by the larger of $184$ and $(21/32)\zeta+92+2272/\zeta$, hence below $(21/32)\zeta+96$. Adding the geometric/origin terms from that proof gives a strict lower bound on $W$ at each stated $\zeta$: uniformly their sum is below $904/9+6+77/6$, and for $n=2$ below $776/9+5+77/6$. No bound on the actual number of positive winds is used.

The former separate high-width join at $s\ge\max(20000e,12e^2)$ only covered $R\le5122$. Do not infer from this widening that the last genuine low-price wide gap has disappeared for arbitrary larger $R$.

