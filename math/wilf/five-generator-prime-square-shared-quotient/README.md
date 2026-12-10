# All primes: shared-quotient rank three at prime-square multiplicity

**Theorem.** Let m=p², p prime, and e=5. Suppose the first two nonmultiplicity primitives a<b span the proper subgroup H of order p, and the next B first spans. Suppose the final primitive E>B shares B's nonzero coset modulo p. This shape needs p≥3 because H requires two distinct nonzero primitive residues. Then W>0 at every conductor, and a uniform actual lower bound is the ceiling of
$$
\frac{p-1}{4}\left((p-2)^2+1+\frac{10}{p}\right)
 +(4p-5)(p-1)
 +\min\left\{2(4p-5),\frac{5(p-1)(p-2)(2p+3)}{6p}\right\}.
$$
In particular W≥22,98,226 respectively at p=3,5,7. The proof uses unequal physical high prices and does not discard their carry.

## Exact carry minimality, including outside p²

More generally take a cheap subgroup H of index q and size n, with two higher prices B,E sharing a quotient generator. If E−B=qδ, a digit t in {0,...,q−1} consists of t mod q high letters. For each j=0,...,q the genuine carry block with j copies of E and q−j of B has cost $L_j=(q-j)B+jE$ and compressed residue $L_j/q\bmod n$. Write u for the two-cheap graph in H and u* for its closure after adjoining **all** these q+1 real carry edges. The true Apéry label at physical residue $tB+qh$ is exactly
$$
tB+\min_{0\le j\le t}\{j(E-B)+u^*(h-j\delta)\}.
$$
Each actual word partitions its high letters into blocks of q and t leftovers; conversely every compressed route lifts. The cheap-only u may be substituted for u* **if and only if** every block has cost at least the true u at its own carried phase. Necessity follows already from digit zero; sufficiency from replacing each q-block by its cheap route. Testing just the two pure blocks is not enough in general.

Inside the stated prime-square hypothesis the gate is automatic, and actually strict: a is a generator of the p-element H, so its cheap diameter is at most (p−1)a<pB≤L_j. There is no genuine p² example with these hypotheses where a p-fold carry is not dominated. Two genuine outside-square controls show precisely what can break:
- <27,30,33,34,37> (index 3, cheap subgroup order 9): 102=3·34 and 105=2·34+37 improve cheap-only labels 129 and 132; full W=198. The corrected u* and actual envelope give value 102 at residue 21, not the cheap-only 129.
- <24,26,28,37,49> (index 2): both pure double blocks are dominated, but 37+49=86 improves the old cheap 110 at residue 14. Full W=131. Therefore testing only pure blocks would incorrectly declare u* unnecessary. Direct labels agree with the all-block envelope.

## Actual price-gap gain in the square

Write Δ=E−B and $f_t(h)=\min_{0\le j\le t}[j\Delta+u(h-j\delta)]$ with q=n=p. Since true primitives cannot share their physical mod-m residue, δ is nonzero mod p. All $f_t\le u$. For t≤p−2, the distinct points jδ for 1≤j≤t have $f_t(j\delta)\le j\Delta$ but $u(j\delta)\ge a$. Thus their cheap mean saves at least $p^{-1}\sum_{j=1}^t (a-j\Delta)_+$. For the final digit let $d=\max f_{p-1}$ and charge its mean by d. At phase $(p-1)\delta$, the j=p−1 branch alone avoids a nonzero cheap distance, so $d\ge\min((p-1)\Delta,a)$. In particular $d\ge p(p-1)$ because Δ≥p, a≥p²+p.

The real maximum C≥(p−1)B+d, and the average cheap-only H label is at most $(p²-1)b/(4p)$ by the Cauchy–Davenport inequality for iterated sums of the set consisting of zero and the two distinct cheap residues in the prime cyclic subgroup. In particular through degree j its size is at least min(p, 2j+1). Summing unweighted distance bounds then gives the stated price-weighted mean. Therefore
$$
W\ge \alpha_p B+\beta_p-\tfrac32(p²-1)
 +(4-5/p)\min((p-1)\Delta,a)
 +\tfrac5{p^2}\sum_{j=1}^{p-2}(p-1-j)(a-j\Delta)_+,
$$
where $\alpha_p=(p-1)(1+5/p²)/4$ and $\beta_p=5(p-1)(1-1/p²)/4$ use b≤B−1. This explicit bound depends on the actual gap Δ.

For the uniform claim, B≥(p+1)² since two distinct cheap multiples of p precede it. On p≤Δ≤a/(p−1), the last two terms have positive slope $(p-1)(19/6-10/(3p))$, so use Δ=p and a≥p²+p. Its saving term is then at least $5(p-1)(p-2)(2p+3)/(6p)$. On Δ≥a/(p−1), drop the savings, but $d\ge a\ge p(p-1)+2p$ gives added gain at least 2(4p−5). Taking the lesser of these gains proves the claimed all-height integer bound.

| m | Actual primitive costs after m | Final max extra d | Uniform W lower | Actual W |
| ---: | --- | ---: | ---: | ---: |
| 9 | 12, 15, 16, 19 | 6 | 22 | 30 |
| 9 | 12, 15, 16, 22 | 12 | 22 | 49 |
| 25 | 30, 35, 36, 41 | 20 | 98 | 145 |
| 25 | 30, 35, 76, 96 | 40 | 98 | 435 |
| 49 | 56, 63, 64, 71 | 42 | 226 | 397 |
| 121 | 132, 143, 144, 155 | 110 | 676 | 1520 |

Full physical Dijkstra and independent literal membership verify both formulas on these six square and two outside-square controls, including strict primitivity. Standalone replay SHA-256 `c5fd21f0e353876bc6e91424e796b52b114b826d0550982c80271e9b3f4dc0ce`.
