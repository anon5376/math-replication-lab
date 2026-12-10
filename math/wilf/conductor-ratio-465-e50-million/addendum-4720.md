# Addendum: the 4.720m bound at embedding dimension 50,000,000

**Theorem.** A numerical semigroup with embedding dimension $e\ge50{,}000{,}000$, multiplicity $m$, and conductor $c\le118m/25$ satisfies Wilf's inequality $en\ge c$, where $n=|S\cap[0,c)|$.

By the [4.715m proof](addendum-4715.md) and the existing [rank split](proof-ranks-and-cubic.md), only the genuine intermediate quartic case remains, on $Q=c/m\in[4.715,4.720]$. In particular the quartic argument does not assume the cubic multiplicity inequality. Use the complete actual canonical squarefree family $F$, its actual three-shadow, and the [real shelf construction](proof-quartic-real.md). Set $D=Q-4$, $d=e-1$, $s=|F|/m$, $\rho=24|F|/d^4$, $t=d|\partial F|/(4|F|)$, and $\nu=en/m$. Use the original shift $z=\max(D/3,Q-T_s/m-1)\le D$ from the real seed. The signed primitive angles are $\theta=\pi(y-(D+1/2)/4)$, where $y\ge0$ is the literal primitive excess above $m$.

## Noncircular rank and shelf prerequisites

The unconditioned raw grid omission $.001602$ gives $\rho<.95$ and $\nu>4.045$ before any signed entropy assumption. At that allowance the matched raw upper $t<1.082750$ yields the wide bound $\rho<.885$, not .884. With the resulting $t>1.0310$ and $\nu>4.06$, the first genuine fifth-shadow charge bounds the omitted quintic fraction by $.0003394$ and the total omission by $.000342$. The same grid now gives $t<1.082520$ and the second wide bound $\rho<.884$.

Only at this point use the previously checked [signed entropy](certificates/e5-97-4700-signed-two-bin-entropy.py) $\log(\rho t^4)>.0165$ and [initial terminal tests](certificates/e5-100-4700-bootstrap-terminal-fine.py) $t>1.05005$. The second fifth charge brings the total omission below $.000187$, so the [reloaded terminal tests](certificates/e5-103-4700-reloaded-terminal-fine.py) at ceiling $.000283$ give $t>1.05035$. Their positive-law comparisons depend on the same accepted offset grid, not on the old conductor chart. A third real fifth-shadow comparison gives $\beta<.0001776$, $\eta\le.000181$, $t<1.082083$, $\rho>.740$ and the independent unweighted floor $\nu>4.528$. The real rank-five family gives $H_5\ge100\beta$; its one surviving marked slot is paid with this same fraction, not with a separate worst-case quintic sample. [Rank arithmetic](certificates/e5-124-4720-rank-wide.py) verifies these steps.

The [absolute and exterior check](certificates/e5-125-4720-absolute-exteriors.py) starts with only $\nu>4.528$ and obtains the independent global $\nu>4.682$. With this latter denominator it separately proves $\nu>4.704$ on $[.829,.877]\times[.330,.375]$ and $[.829,.856]\times[.375,.440]$, and $\nu>4.710$ on $[.829,.856]\times[.300,.330]$ in $(\rho,z)$. These local floors are never assumed in their own proofs.

## A physical parent window and one positive rejection budget

Choose the principal first-root axis using the literal real support as in the [physical axis proof](addendum-4715.md); none of the subsequent marked claims rotates or conjugates the primitive labels. Independently check the phase bounds at $|\mu_2|=.532,.538,.542,.555$, the peak amplitude cuts, the one extra [third-mode cut](certificates/e5-129-4720-third-cap.py) at $.834\le\rho\le.835$, and the [ordinary real profiles](certificates/e5-130-4720-ordinary-profiles.py). The lower-amplitude angular bands are checked directly, not inferred from the $.555$ branch.

An accepted quartet has $\sum y_i=D+u$ with $0\le u\le1$, so every label in it has $0\le y\le D+1$. The circular angle interval $[-1.835,-.959]$ therefore contains no label used by any accepted quartet. Removing the labels in this interval, of primitive mass $p$, preserves the entire accepted family, its three-shadow and its accepted grid. The normalized variables become $\rho'=\rho/(1-p)^4$ and $t'=(1-p)t$; the invariant $\rho't'^4=\rho t^4$ is unchanged. The same positive-law wide bound applies to the thinned universe: the grid error is unchanged and $t'\le1.082083<1.082520$. Thus $p<.016$ for $\rho\ge.829$, with $p<.014$ for $\rho\ge.837$. No labels are removed from a marked estimate; this only bounds their mass.

For an actual completing window of mass $P$ at depth $v\ge z$, its labels have excess in $[(D+2v)/3,v+(D-z)/3]$. Set $K=-1.397$, $a=.438$ and $C_0=\cos a$. The degree-two real test
$
 h(\theta)=(C_0-\cos(\theta-K))(1-\cos(\theta-\gamma))
$
is nonnegative outside the unused interval. Its primitive expectation is at least $P\inf_H h-p\sup_{[-1.835,-.959]}(-h)$; the two sets are disjoint. Direct expansion expresses the same expectation in $\mu_1,\mu_2$. This is one assertion about the actual completing-parent population, not an independently placed probability.

For the compatible first-mode lower, use the actual positive law $\mu^{*4}=\rho W+B*\mu+C_{\mathrm{rej}}$. At any tested shadow ceiling $T_*\ge t$, thin the actual failed-prefix submeasure $B$ to mass $b=1-\rho T_*$, and transfer the omitted product to $C_{\mathrm{rej}}$; its mass is $c_*=\rho(T_*-1)$. Let $x=|\mu_2|$, $r=|\mu_1|$, $\phi=\arg\mu_1$ and $\psi=\arg\mu_2$, in the physical convention. The aligned even equation gives one common deficit bound $x d_B+d_C\le\sigma=bx+c_*+\rho\epsilon_2-x^4$. Projecting the first equation at a direction $\xi$ then gives
$
 \frac{2\rho}{\pi}\cos\xi-r^4\cos(4\phi+\xi)
 \le b r|\cos(\xi+\phi+3\psi/2)|+
 c_*|\cos(\xi+2\psi)|+\epsilon_1
 +\sqrt{\frac{\sigma}{2}\left(
 \frac{r^2b}{x}\sin^2(\xi+\phi+3\psi/2)
 +c_*\sin^2(\xi+2\psi)\right)} .
$
Here the square root follows from one Cauchy–Schwarz using the two positive rejections and the single even deficit. In the tested directions $\cos(4\phi+\xi)>0$; use the resulting lower bound for this same $r$ in the expectation of $h$. The [80 window checks](certificates/e5-132-4720-actual-window.py) use the actual signs and literal minimum $P$ and $z$ in every row. The bounds used conditionally at $t\le1.052$ imply $t>1.052$ only for their stated marked classes. The separate untyped [local shadow check](certificates/e5-131-4720-local-shadow.py) gives $t>1.05045$ on $[.83527,.840]$. The [high-density test](certificates/e5-126-4720-high-density-shadow.py) gives $t>1.052$ on $\rho\ge.875$, without marked hypotheses.

## Same-amplitude extra prefix score

For a real chart use the ordinary tall score with a fixed centre $\kappa$. Test additional score on the prefix of length $U=.130<\min(D_l/3,z_l,5-Q_h)$. On an actual earlier-free top row at offset $u$ with $k$ tall marks, their summed depths are at least $D-3u$. With physical cancelling phase $v^*=(D+1/2)/4-\kappa+\psi/(2\pi)$, the sum of cosine deficits is at least
$
 L=\min\!left(1,k\left[1-\cos\!left(2\pi\min\!\left(\tfrac14,
                  \tfrac{(D-3u-kv^*)_+}{k}\right)\right)\right]\right).
$
Use convexity up to one-quarter turn; any coordinate beyond that cutoff on the certified allowed interval through three-quarter turn pays at least one itself. The extra normalized score for that branch has the hinge $[xL-k\delta]_+/(1+x)$, together with any slots in excess of the original tall tally. If there is a genuine earlier parent instead, its depth is at least $z$, so retain the corresponding single earlier return separately. A missing row has no such return.

For each positive prefix length $w\le U$, a genuine earlier row has a completing primitive in $[v,v+w]$ for an earlier parent of depth $v\ge z$. Hence its mass is at most $\gamma\,\mathrm{cap}_D(z,w)$, where $\gamma$ is the seed's true earlier-parent budget and $\mathrm{cap}_D$ is the uniform-grid primitive interval bound from the base proof. Only the true nonquintic omission allowance $\alpha$ can apply here since $U<5-Q_h$. Retain both cumulative bounds at $w=U/2,U$ on a single earlier-or-missing submeasure, and use the exact capacity of each row. Its maximizing debit is fractional greedy with nested capacities. Charge an additional $\alpha\sup R_i$ for the possible credited return on missing rows, independently of the original six-slot reserve. No missing row is assumed to possess a parent.

For the matched version the genuine row bonus as a function of $x$ is increasing and $.312$-Lipschitz: each normalized hinge has slope at most $1+4\cdot.05$, scores are at most two, and the total prefix length is $.130$. Taking the minimum over the same admissible row allocations preserves both properties. The outward row capacities and chosen short subsidy are fixed within a comparison chart. In the same chart the quintic-paid height side has slope greater than $.36$ in $x$, so the difference is maximized at the **same** outward even root, with any independently established amplitude cap. At fixed density that root increases with the shadow variable while the full height target decreases; along the lower shadow-critical curve it decreases with density while the target increases. Subtracting the increasing bonus preserves both monotonicities. The comparison can therefore retain its existing clipped density cusp and evaluate the extra bonus at the matched amplitude. All interval arithmetic uses rational outward inequalities. Approximate centres are ordering suggestions only.

## Closed parameter seams

The [exterior proof](certificates/e5-125-4720-absolute-exteriors.py) covers $\rho\le.815$, $z\le.300$, the high left/right exteriors and the intermediate region $z\ge.425$. The [high-density real comparison](certificates/e5-127-4720-high-density-exterior.py) covers $[.875,.884]$ for all $z$. The [high real cover](certificates/e5-133-4720-higher-real.py) covers $[.825,.856]\times[.375,.425]$; the [low real cover](certificates/e5-134-4720-low-real.py) covers $[.815,.875]\times[.300,.375]$ in 70 closed rectangles. Their primitive phase prerequisites are the [five phase checks](certificates/e5-128-4720-physical-phase.py) and the actual window and shadow checks above. Since $D/3\le z\le D$, these sets cover the entire remaining quartic case, including all boundary values.

## Replay the delta

Run the following commands from the base theorem directory. Each accepted comparison is rational; the two real atlas scripts may suggest centres using floating point, but certify each accepted centre separately.

```sh
set -e
python3 -I -B certificates/e5-124-4720-rank-wide.py
python3 -I -B certificates/e5-125-4720-absolute-exteriors.py absolute
python3 -I -B certificates/e5-125-4720-absolute-exteriors.py exterior
python3 -I -B certificates/e5-126-4720-high-density-shadow.py .875 1.052
python3 -I -B certificates/e5-127-4720-high-density-exterior.py
python3 -I -B certificates/e5-128-4720-physical-phase.py low
python3 -I -B certificates/e5-128-4720-physical-phase.py high
python3 -I -B certificates/e5-128-4720-physical-phase.py below
python3 -I -B certificates/e5-128-4720-physical-phase.py lowest
python3 -I -B certificates/e5-128-4720-physical-phase.py peak
python3 -I -B certificates/e5-129-4720-third-cap.py
python3 -I -B certificates/e5-130-4720-ordinary-profiles.py
python3 -I -B certificates/e5-131-4720-local-shadow.py 1.05045 verify
python3 -I -B certificates/e5-132-4720-actual-window.py
python3 -I -B certificates/e5-133-4720-higher-real.py .825,.826,.827,.828,.829 .375,.425
python3 -I -B certificates/e5-133-4720-higher-real.py .829,.834,.835,.837,.839,.843,.850,.856 .375,.425
python3 -I -B certificates/e5-134-4720-low-real.py .815,.819,.825,.829,.834,.835,.837,.839,.843,.850,.856,.862,.869,.875 .300,.315
python3 -I -B certificates/e5-134-4720-low-real.py .815,.819,.825,.829,.832 .315,.350,.375
python3 -I -B certificates/e5-134-4720-low-real.py .829,.832,.834 .315,.325,.330,.340
python3 -I -B certificates/e5-134-4720-low-real.py .834,.835,.83527,.8356,.8361,.837 .315,.325,.330,.340
python3 -I -B certificates/e5-134-4720-low-real.py .832,.834,.835 .340,.375
python3 -I -B certificates/e5-134-4720-low-real.py .835,.83527,.8356,.8361,.837 .340,.375
python3 -I -B certificates/e5-134-4720-low-real.py .837,.839,.843,.847,.850,.853,.856 .315,.340,.375
python3 -I -B certificates/e5-134-4720-low-real.py .856,.859,.862,.866,.869,.875 .315,.345,.375
```
