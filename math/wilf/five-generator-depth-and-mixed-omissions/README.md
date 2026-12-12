# Five generators: conductor floors and mixed omissions

Let a numerical semigroup have exactly five minimal generators, multiplicity $m$, conductor $c$, and genus $g$. Write $W=4c-5g$, and let $H=c+m-1$ be the maximum of its Apéry set modulo $m$.

**Theorem.** If $W<0$ and $m\ge31$, then:
- $c\ge6m+8$ when $31\le m\le69$;
- $c\ge5m+7$ when $m\ge70$;
- the canonical Apéry section contains at least seven mixed minimal omissions in its complement.

The last statement means there are at least seven coordinatewise-minimal omitted words with at least two nonzero coordinates. For it use the lexicographically least factorization of each actual Apéry minimum, with any fixed ordering of the four nonmultiplicity generators. More generally it holds under any translation-invariant tie order. This does not prove Wilf for five generators or for larger embedding dimension.

## Physical cap for $31\le m\le69$

The four minimal generators other than $m$ have distinct nonzero residues and are themselves Apéry minima. Hence, under a bound $H\le B$, they all have the form $m+r_i+k_i m\le B$ with distinct positive residues $r_i$ and $k_i\ge0$. Enumerate residues in increasing order; no assumption on the ordering of the lifted generator costs is needed.

If $B=6m+5$, any nonmultiplicity factorization of a weight at most $B$ uses at most five letters. If $B=7m+6$, it uses at most six. Raising a lift leaves the residue of every word fixed and can only increase its cost. Consequently failed coverage at the minimum remaining lifts prunes the entire higher part of a branch. At each surviving full tuple, the actual minima are exactly the first weight in every residue. They contain no copies of $m$, and the genus is $\sum_r(\operatorname{Ap}_r-r)/m$. The verifier may admit redundant four-generator presentations, which is safe for exclusion using the five-generator score.

Two independent checks give the following ledgers. One uses capped integer bitsets and validates minima by literal monomials. The other uses literal monomials for coverage and bounded-step shortest-residue relaxation for the values.

| Physical band | Residue supports | First lifts passing cap | Branch visits | Capped leaves | Leaves in stated band | Minimum $W$ in band |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| $H\le6m+5$ | 11,096,007 | 77,581 | 742,437 | 123,229 | 123,229 | 51 |
| $6m+6\le H\le7m+6$ | 11,096,007 | 695,043 | 8,550,755 | 1,788,559 | 1,662,305 | 62 |

The minima are realized respectively by $\langle34,37,39,42,93\rangle$ and $\langle31,44,48,58,77\rangle$. These are bounded conductor results, not statements about all heights in this multiplicity range. Counts are of residue supports, branch visits, and capped tuples, not counts of distinct numerical semigroups.

## Large multiplicity and degree at most five

For $m\ge70$ we show, at arbitrary conductor, that Wilf holds if each actual Apéry minimum admits at least one factorization of degree at most five. To choose a hereditary section in this argument, break ties by least degree, then lexicographically. A divisor of a chosen word must itself be the chosen representative of its residue: a lower-cost or earlier equal-cost replacement would improve the original word after adding the remaining factorization.

There are 126 words of degree at most five. A minimal omitted word and its winning word in the same residue have disjoint supports. Otherwise cancel a common coordinate to contradict optimality of an actual proper divisor. Two different minimal omitted words with intersecting supports cannot share a winning word: cancelling their componentwise common part would give two distinct actual proper divisors of equal residue. Thus the support-three and support-four minimal omissions have distinct winners among zero and the 20 possible positive pure-axis words. Of the 50 support-three or support-four degree-six words, at most 21 can be minimal omissions. Each of the other 29 has an omitted degree-five immediate divisor, and each such divisor accounts for at most four of the 29. This removes at least eight of the 126 words and proves $m\le118$ in the hypothesized degree class.

The replay covers all four-residue supports for $70\le m\le118$. Multiplication by units gives 3,260,140 orbits and accounts for 163,724,925 labelled supports; the 977 covering orbits have 36,100 labelled supports. For each covering support, list all degree-at-most-five words per residue, discarding componentwise-dominated words. On the hypothesis their minima at actual normalized weights $\gamma_i=a_i/H$ give the true normalized Apéry costs. Therefore a singleton list gives a mandatory row $\gamma\cdot w\le1$, each unit word gives an actual cap, and any member of a residue list or the constant cap 1 gives an affine upper bound for that residue's normalized cost. The height lower bound $H_*$ is the minimum across unit-labellings of the maximum residue distance at their first legal lifts; by monotonicity $H\ge H_*$. These first lifts are not assumed to be primitive.

The replay builds and exactly checks nonnegative rational combinations of those rows giving
$$
 4-5\overline{w}/H\ \ge\ \frac{3(m-1)}{2H_*},
$$
where $\overline{w}$ denotes the physical mean Apéry weight. The witness search may use floating-point proposals but every accepted row and conic coefficient is verified by exact integer determinants, including coefficient equality and the final bound. Multiplying by $H\ge H_*$ and applying $W=4H-5\overline{w}-3(m-1)/2$ proves the claim. There are no conditional branches in the final 977 certificates.

If $H\le6m+5$, every Apéry element uses at most five nonmultiplicity generators because each costs at least $m+1$. Thus a negative five-generator example for $m\ge70$ has $H\ge6m+6$. Together with the bounded ledger this yields $H\ge6m+6$ for every negative case with $m\ge31$.

## Seven mixed omissions are necessary

This last step is geometric. Let $D$ be the finite hereditary canonical section of four-dimensional words and $w_i(x)=a_i x_i$. For a word $x\in D$ write $h_i(x)=H-w(\operatorname{head}_i(x))$, where the head extends coordinate $i$ to its actual final value in the fibre. Averaging each initial fibre shows
$$
 \mathbb E_D h_i=H-\overline{w}-\mathbb E_D w_i,
 \qquad
 \sum_{i\ne j}\mathbb E_D h_i-\mathbb E_D w_j=3H-4\overline{w}
$$
for every scan axis $j$. Thus one axis whose fibres have total other-head slack at least the total $j$-cost suffices for $\overline{w}\le3H/4$.

Suppose there are at most six mixed minimal omissions. On a true $j$-fibre of length $\ell$, the set of other coordinates lying below an omission threshold is fixed. If an omission is active at some level and has a single such blocker, its own coordinate head remains below that threshold. It cannot obstruct any pair of simultaneously extended heads at that level. Two blockers can obstruct only their own pair, and three blockers cannot obstruct any pair. A pure cap is respected by both heads independently.

Every drop of an outside-axis endpoint as the $j$ level increases uses a distinct mixed omission containing $j$ and having a single outside blocker. Once the old endpoint becomes impossible, the newly activated omission must require exactly the changing head coordinate in addition to the new $j$ level; the actual fibre word still exists. Such an omission can cause only one drop in these three staircases. If the joint number of drops is at least four, at most two omissions can obstruct pairs, so there is one pair simultaneously extendable at every level $u$. Its two slacks sum to at least $H-w(x_{-j},u)\ge a_j(\ell-1-u)$, and summing over $u$ pays the full $j$-cost.

With at most three drops, let the three endpoint staircases have run lengths $n_{ir}$. Each run contributes slack at least $a_j n_{ir}(n_{ir}-1)/2$. The square sum $\sum n_{ir}^2$ is at least $\ell(\ell+2)$ for $\ell\ge4$ by Cauchy and the at-most-six total runs. For $\ell=3$, each split reduces the square sum by at most four, so it remains at least 15; length one is immediate. At length two, at most two splits also suffice. Thus only length two with three drops can fail this bound. At its level zero, any omission containing $j$ is inactive. If at most two omissions do not contain $j$, a simultaneous other-head pair exists there and already pays $a_j$. Otherwise exactly three omissions contain $j$ and three do not; the three containing $j$ caused the three internal drops, and all are blocked at the fixed outside word. Therefore none of the mixed omissions can stop the actual fibre, so its end at level one means the pure extent of $j$ is one.

If all axes had this potential exception, every pure extent would be one, giving $|D|\le16$, contrary to $m\ge31$. Thus a good scan axis exists, $\overline{w}\le3H/4$, and $W\ge H/4-3(m-1)/2>0$ when $H\ge6m+6$. This contradicts a negative example. The other-height case was already excluded above.

## Replay

Node.js and Python 3 suffice. The depth code uses integer bitsets or bounded integer paths. For reproduction, run the five exact computations below and compare the two finite-band ledgers.

    node low-bitset.js > lower-a.jsonl
    node low-paths.js > lower-b.jsonl
    node high-bitset.js > upper-a.jsonl
    node high-paths.js > upper-b.jsonl
    node rank-five-duals.js > rank-five.jsonl
    python3 verify-ledgers.py

The two depth searches emit JSON lines; the rank-five replay ends with its JSON summary. Supplemental physical controls are executable as `node physical-controls.js`. No external solver or dataset is needed.
