# Exact five-generator Wilf search: three generators in the first layer

We exhaust two named finite bands of five-generator numerical semigroups at multiplicities $31\le m\le36$. There is no Wilf counterexample in these bands. These counts are not for every five-generator semigroup at those multiplicities, and the positive margins below do not prove the full conjecture.

Let $c$ be the conductor, $g$ the genus, $n=c-g$ the count of members in $[0,c)$ including $0$, and $W=5n-c$. A counterexample requires $W<0$; equality is not a counterexample. For the reported eligible counts the filters are $c>4m$ and $g>100$, strengthened to $g>120$ if $m\mid c$. The search also carried a maximum-Apéry cap $C=c+m-1<1250m$, which is vacuous in these two finite bands. “Deep” means eligible and $c>8m$. All genuine rows are checked for negative $W$ before these reporting filters. The genus filter reflects the [published genus verification](https://doi.org/10.1016/j.jalgebra.2024.10.028).

## Finite bands

Choose distinct $1\le r_1<r_2<r_3<r_4<m$. F1 uses the four other generators $m+r_i$. F2 chooses one marked $r_i$ and replaces its generator with $km+r_i$ for exactly $k=2,3$. Each tuple is counted once per band. Reject nonunit common gcd or any redundant putative generator; confirm the true conductor by exact membership. The two bands are disjoint; totals are not added to unrelated searches with overlapping candidates.

| $m$ | F1 slots | F1 eligible | F1 deep | F2 slots | F2 eligible | F2 deep |
|---:|---:|---:|---:|---:|---:|---:|
| 31 | 27,405 | 16,190 | 991 | 219,240 | 163,726 | 29,757 |
| 32 | 31,465 | 21,931 | 1,703 | 251,720 | 191,426 | 50,168 |
| 33 | 35,960 | 29,674 | 1,936 | 287,680 | 231,952 | 57,721 |
| 34 | 40,920 | 35,374 | 2,762 | 327,360 | 259,920 | 81,045 |
| 35 | 46,376 | 44,100 | 3,328 | 371,008 | 307,212 | 86,487 |
| 36 | 52,360 | 48,347 | 5,526 | 418,880 | 336,278 | 133,981 |
| Total | 234,486 | 195,616 | 16,246 | 1,875,888 | 1,490,514 | 439,159 |

The combined finite bands contain 1,686,130 eligible cases (455,405 deep). Their lowest raw margin is $51$ for $(34,37,39,42,93)$ with $(c,g,n)=(144,105,39)$. Their lowest ratio is $53/172$ for $(36,37,50,51,105)$ with $(c,g,n,W)=(172,127,45,53)$. The deep ratio minimum is $174/296$ for $(36,65,66,71,106)$ with $(c,g,n,W)=(296,202,94,174)$.

## Reproduction

Use Python 3.10 or newer, standard library only. Save the companion verifier as `verify.py` and run `python3 verify.py F1 F2`. Run `python3 verify.py finalists` for the exact Apéry rows and arithmetic of the leaders. Do not use `-O`; it would disable expected-output checks. The verifier uses exact integer reachability bitsets built by binary-doubling shifts. Finding $m$ consecutive reachable integers establishes that subsequent integers are reachable by adding $m$. A generator is rejected if expressible using earlier, smaller generators. Neither computation calls the other. The main search independently used weighted shortest paths on residues.

Verifier SHA-256: `251c0f7e208f4d502a7c31f5c0e75aca4dd1b469f3d579b557d3c1100fe3798c`.
## Separate extension: larger height of a fourth generator

This is logically separate from F1/F2. For each cheap triple $B=(m,m+r_1,m+r_2,m+r_3)$ with $\gcd(B)=1$, the F3 code enumerates every remaining residue $s$ and all heights $k\ge4$ that could be primitive. If $w_B(s)$ is the least element of $\langle B\rangle$ in residue $s\pmod m$, then $km+s\ge w_B(s)$ makes $km+s$ already a member of $\langle B\rangle$. Thus the upper height is exactly $(w_B(s)-s)/m-1$. At smaller heights the new generator is primitive; the three cheap generators remain primitive since their residues are distinct and each is strictly less than $2m$. This cutoff gives 1,388,458 F3 candidates, of which 1,384,236 meet the reporting filter and 859,070 are deep. No negative margin was found. The lowest deep ratio over the three enumerated bands combined is $145/300$ for $(36,65,67,70,256)$, with $(c,g,n,W)=(300,211,89,145)$. Run `python3 verify.py F3` to reproduce this separate finite calculation. The three enumerated bands are disjoint and contain 3,070,366 eligible cases in total; none is a counterexample or an equality case.

For the disconnected-cheap-triple branch let $d=\gcd(B)>1$ and call the fourth generator $A$, with $\gcd(A,d)=1$ required for a numerical semigroup. Put $T=\langle B/d,A\rangle$. Then
$$
S=\bigsqcup_{j=0}^{d-1}(jA+dT),\qquad
c(S)=d c(T)+(d-1)(A-1),\qquad
g(S)=d g(T)+\frac{(d-1)(A-1)}2 .
$$
Indeed, reduce the $A$ exponent mod $d$; each $jA+dT$ is in a different mod-$d$ class. If $w'_r$ are Apéry values of $T$ modulo $m/d$, the $m$ Apéry values of $S$ modulo $m$ are precisely $jA+d w'_r$. Maxima and sums give the formulas. In this branch $T$ has multiplicity $m/d\le18$ and embedding dimension at most five; [known small-multiplicity verification](https://doi.org/10.1007/s00454-021-00344-x) implies $5(c(T)-g(T))\ge c(T)$. Consequently
$$
W(S)=d\,[5(c(T)-g(T))-c(T)]+\frac32(d-1)(A-1)>0 .
$$
Taken together with the finite check on every genuine row, this gives coverage at all heights for $31\le m\le36$ **only when at least three non-multiplicity generators lie strictly between $m$ and $2m$**. Distinct non-multiplicity generator residues are automatic under minimality, since a larger same-residue generator would differ from a smaller by a positive multiple of $m$. Nothing here covers the other generator-height patterns at these multiplicities.

## Companion exact checks

The [multiplicity-31 two-heavy band](m31-two-heavy/README.md) adds
4,264,516 eligible cases with exactly two non-multiplicity generators below
$2m$. It is disjoint from the bands above, bringing their exact eligible
total to **7,334,882**, with no counterexample or equality. These
bands still do not cover every five-generator semigroup at multiplicity 31.

The [high-depth affine ray](high-depth-affine-ray.md) is a separate exact
family from the targeted search. Its normalized Wilf margin tends to
$39/136$, which is positive. Its members are not included in the finite
total.
