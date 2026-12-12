# Addendum: the 4.685m bound at the same embedding dimension

Together with the [4.68m extension](addendum-468.md), this proves, for every multiplicity,
$$
 e\ge 50{,}000{,}000,\qquad c\le \frac{937}{200}m
 \quad\Longrightarrow\quad en\ge c.
$$
The only new case is true intermediate quartic $Q=c/m\in[4.68,4.685]$. The [rank division](proof-ranks-and-cubic.md) and lower conductor groups are unchanged. The quartic laws, marked slots, and actual four-shelf forward and disjoint-anchor estimates are those in the [base](proof-quartic-real.md) and the preceding addenda.

## Independent inputs and closed seams

At $Q_{\max}=4.685$ the recharge gives $\eta=.001504$ and $\alpha=(6Q_{\max}+100)/e$. The relative odd error is $.001827$; the absolute high-density odd/even errors are $.001599/.001319$. Use the true relative even $\eta/(1-\eta)+\mathrm{mesh}$ in the low-density real tests. The $\lambda=.69$ weak shelf comparison gives $t<1.0784$ and $\rho>.751$. The wide phase bound gives $\rho<.883$; the weak absolute lower $\nu>4.48$ then feeds its independent stronger comparison. Signed entropy gives $G_4=251/250$, and a fresh terminal four-law replay through all 72 harmonic/orientation tests gives $t>1.05005$ on the new strip (461,970 exact visited rectangles).

The global real absolute comparison gives $\nu>4.650$. The ordinary density exterior covers all true $z$ for $\rho\le.831$ and $\rho\ge.847$. In the high exterior the weighted comparison only uses the band upper endpoint through clipping to $(G_4/T)^4<.847$, so the same calculation covers the entire $[.847,.883]$. The marked exterior covers $z\le.320$ and $z\ge.370$ in the remaining density band, including their seams. The sharper independent absolute floor $\nu>4.675$ is used **only** on
$$
 [4.68,4.685]\times[.320,.370]\times[.831,.847]
 \quad\text{in }(Q,z,\rho).
$$
Its 125 exact visited nodes use only the previous global floor $\nu>4.650$ in their forward estimates.

## Complementary unavailable extensions at an ordinary tall parent

Set $s_2=(D-z)/3$, $D=Q-4$. Let the actual primitive short prior $S=\{y\le s_2\}$ have mass at least $.17$, and suppose some actual earlier Type-2 completion window $H=J_2(v')=[(D+2v')/3,v'+s_2]$ has mass at least $.4$. At ordinary tall parent $0<v\le z$, the score counts only true offsets $0\le u<z$, with $u=y-v$. The lower endpoint of $J_2(v')$ is at least $z+s_2$. Hence at $v\le s_2$ its entire $H$ prior is unavailable in the tally, because $u\ge z$. At $v>s_2$ the whole $S$ prior is unavailable instead, because $u<0$. The same actual score $f(u)=1+\cos(2\pi(u-.125))$ values both removals.

If the selected $v'\le.42$, the first removal gives more than $.05317$ at every $v\le s_2$. If $v'\ge.42$, the moving arc of its actual completing primitive excesses forces the physical $\arg\mu_2>0$ when $|\mu_2|\ge.571$: thin the prior in $H$ to mass $.4$, its primitive even moment lies within $.4\pi$ times its outward arc width of the arc-center vector, and the remainder lies in a disk of radius $.6$. In each of the 2,630 closed $Q,v'$ boxes this disk excludes the entire tested physical nonpositive-angle range $[-.810,0]$. The distance from its center increases with the radius $|\mu_2|\ge.571$. The direct real first-moment projections pin the physical principal root and give the outward even angle bounds via $|\mu_2-\mu_1^2|\le1-|\mu_1|^2$. In this deep case phase misalignment supplies over $.02577$ at $v\le s_2$.

On $v>s_2$ the signed ambient phase loss and the unavailable short score together always give more than $.0139$, regardless of whether the selected earlier window was shallow or deep. Thus spend the smaller $.013$ on ordinary parents only, obtaining
$$
  H_{\rm tall}\le (1+|\mu_2|-.013)sg+.013\gamma .
$$
The earlier outlier parents retain their own separate signed unused-capacity estimates; they are not charged this ordinary removal.

## Exhaustive real comparison

| Actual core case | Real comparison | Exact visited nodes |
|---|---|---:|
| $|\mu_2|\le.571$ | Take the better of the standard matched-density upper and the direct multiplier $1.571$. | 2314 |
| $|\mu_2|>.571$, $\Pr(S)<.17$ | A Type-2 parent retains three distinct labels in $S$. Its normalized total count is at most $\min(\gamma,4(.17)^3/\rho_{\min})$. | 292 |
| $|\mu_2|>.571$, $\Pr(S)\ge.17$, all true completion windows have mass below $.4$ | Upper-charge the actual Type-2 windows by $.4$ with their genuine unused credit. | 1432 |
| $|\mu_2|>.571$, $\Pr(S)\ge.17$, some true completion window has mass at least $.4$ | Apply the ordinary-parent improvement at center $.125$, leaving the earlier charges distinct. | 1536 |

The two-slot alternatives drop the third mandatory lower integral before charging their scored slots. The earlier-count estimate comes from the distinct triple count and $\rho=24N_4/d^4$, with $N_4\le m$. The independent complete three-slot estimate remains allowed. On the shadow-saturated density branch the derivative comparison checks the smaller factor $1.5-.013$; endpoints of the density, conductor, and marked intervals are included. The smallest strict real core gap exceeds $10^{-6}$.

## Added exact sources

In replay order: [60](certificates/e5-60-4685-rank-and-absolute.py), [61](certificates/e5-61-4685-signed-entropy.py), [62](certificates/e5-62-4685-wide-coarse.py), [63](certificates/e5-63-4685-terminal-coarse.py), [64](certificates/e5-64-4685-terminal-four-law.py), [65](certificates/e5-65-4685-local-absolute.py), [66](certificates/e5-66-4685-density-exterior.py), [67](certificates/e5-67-4685-marked-exterior.py), [68](certificates/e5-68-4685-two-sided-ordinary.py), [69](certificates/e5-69-4685-four-core-cases.py).

```sh
for cert in certificates/e5-6[0-9]-4685-*.py; do
    python3 -I -B "$cert" || exit 1
done
```

Additional source SHA-256:

```text
cd4177333cd3ccd4bf37f6a341f997a0874e314bfe733cb53a69c08ed63bbda5  certificates/e5-60-4685-rank-and-absolute.py
f5201be143a5470751a33f1577d2bbb79b62da7f201cdf849f9bfe901cbf5cd4  certificates/e5-61-4685-signed-entropy.py
b9a2954591cc0089eadd8ce0f27fccfbf1d8d5e529aa14767856cbb1894d3868  certificates/e5-62-4685-wide-coarse.py
fdf6d47faf265655397d8c8ddb73d1be32fb3f8fd16cebb86d214b1e41178991  certificates/e5-63-4685-terminal-coarse.py
3780541a43f56b61ba6b90dca79e04a27db197a8e0b289836b35b5611152bc81  certificates/e5-64-4685-terminal-four-law.py
6af4ae3d14bdf8540032d6804a826f785974c6e967d40668dce7d9778de5ae5a  certificates/e5-65-4685-local-absolute.py
77ac2fdcf38da14fd08408a0b8586b2e0028925c3ad3a44c927fa66ae6348f6a  certificates/e5-66-4685-density-exterior.py
220235386895964a87b5820507c0064a536e73c9f317e2f3df4f86358fa63e7f  certificates/e5-67-4685-marked-exterior.py
1dac8110bf28640811a9740e94c55c22620cf79feef46d5fffaac31e2c405441  certificates/e5-68-4685-two-sided-ordinary.py
044d3f8648abf6c9922b7bd64424ad565651928ca8ce461a002cce7d6903b6c2  certificates/e5-69-4685-four-core-cases.py
```
