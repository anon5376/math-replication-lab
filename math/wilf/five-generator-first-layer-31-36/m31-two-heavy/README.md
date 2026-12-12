# Multiplicity 31: exactly two first-layer siblings

A five-generator numerical semigroup of multiplicity $31$ is a numerical semigroup with a unique five-element minimal generating set. In this note's shape, exactly two non-multiplicity generators lie between $31$ and $62$; denote them by $31+a<31+b$. The two others are $X<Y$, both above $62$. This exhausts every height in this shape; it makes no claim when zero or one non-multiplicity generator lies in the first layer.

## Exact finite enumeration

For each of the $\binom{30}{2}=435$ cheap pairs, let $B=\langle31,31+a,31+b\rangle$. It is numerical because $31$ is prime. Distinct generators of a minimal numerical semigroup generating set have distinct nonzero residues modulo $31$ apart from the multiplicity itself: if two shared a residue, their positive difference would be a multiple of $31$ and the larger would be redundant.

For every remaining residue $r$, enumerate $X=31k+r$ at heights $k\ge2$ satisfying $X<w_B(r)$, with $w_B$ the Apéry set of $B$ modulo $31$. This is necessary and sufficient for $X\notin B$, since all elements of $B$ in residue $r$ are exactly $w_B(r)+31\mathbb{N}$. Next compute $w_{B+X}$ exactly. For every remaining residue $s\ne r$, enumerate $Y=31j+s$ at heights
$$
\max\left(2,1+\left\lfloor\frac{X-s}{31}\right\rfloor\right)
\ \le j <\frac{w_{B+X}(s)-s}{31}.
$$
The lower bound means $Y>X$; the upper bound means $Y\notin\langle B,X\rangle$. The first-layer generators remain primitive because each is below twice the multiplicity and the larger has a different residue. Also $X$ cannot become redundant using the larger $Y$. Thus the screened tuples are exactly the genuine parameterized five-generator semigroups, with no duplication.

Before the second Apéry cutoff, the coarse number of possible pairs of high generators for a fixed cheap pair is $( (\sum H_r)^2-\sum H_r^2 )/2$, where
$$
H_r=\max\left(0,\frac{w_B(r)-r}{31}-2\right).
$$
Sum over the 435 cheap pairs to obtain 6,283,556 coarse slots. The sequential cutoff retains 4,268,036 genuine tuples. Direct integer membership decides all signs, including rows outside the reporting filters. No negative margin was found.

With $c>4m$, $g>100$ (or $g>120$ if $m\mid c$), and the vacuous $C=c+m-1<1250m$ cap, 4,264,516 cases qualify, including 3,805,238 with $c>8m$. The lowest raw $W$ is 72; the lowest $W/c$ is $85/205$. In the deeper bucket the lowest raw and normalized margins occur at the same semigroup:

| Criterion | Generators | $c$ | $g$ | $n$ | $W$ |
|---|---|---:|---:|---:|---:|
| Raw | $(31,32,57,81,84)$ | 168 | 120 | 48 | 72 |
| Ratio | $(31,44,53,90,91)$ | 205 | 147 | 58 | 85 |
| Deep raw and ratio | $(31,56,57,123,152)$ | 261 | 183 | 78 | 129 |

Run `python3 verify.py` with Python 3.10 or newer, without `-O`. It checks true primitive status and the direct reachability conductor window for every tuple and prints exact Apéry labels for the finalists. The separate first-layer F1/F2/F3 packet covers three or four first-layer siblings, so the union of the two scope statements covers all multiplicity-31 five-generator tuples with **at least two** first-layer siblings. This is not a general multiplicity-31 result.
