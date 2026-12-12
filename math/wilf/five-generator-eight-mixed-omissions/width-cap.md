# Seven mixed omissions: a negative e5 case has pure extents at most five and m at most 625

## 1. The only large-p scanner trap

Use the earlier true-head notation and the elementary single-scanner equality
$
 \sum_{i\ne j}\mathbb E h_i-\mathbb E w_j=3H-4\bar w.
$
Fix a scanned axis $j$, with pure extent $p$, in a shape with total number of mixed omissions at most seven. Let $b$ count internal drops across its three other-axis head staircases on a fixed actual j-fibre of length $\ell$. Each drop needs a distinct active unique-blocker omission. An active omission with exactly two outside blockers can forbid one pair; one with exactly one blocker cannot obstruct any simultaneous pair of its true other-axis heads. If at most two possible pair obstructions remain, a single jointly true pair pays each level $u$ by head-sum at least $H-w(x_{-j},u)\ge a_j(\ell-1-u)$.

Thus $b\ge5$ pays by the preceding pair rule. When $b=4$ and $\ell<p+1$, the first missing word in this j-fibre is stopped at level $\ell$ by a distinct omitted word involving $j$, with j-threshold $\ell$, inactive at every true level. It cannot be one of the four drop witnesses and cannot obstruct a pair on this fibre. Hence there are again at most $7-4-1=2$ possible pair obstructions. When $b=4$ and the length is the full $p+1\ge6$, the integer run-count minimum has $\sum 1/r_i\ge4/3$, from run counts $(2,2,3)$, and the squared run sum is at least $(4/3)\ell^2\ge\ell(\ell+2)$. At full length $\ell=5$ this inequality still holds by the integer run lengths: respective minimum sums for counts $(5,1,1),(4,2,1),(3,3,1),(3,2,2)$ are $55,45,43,35$. The piecewise-linear run slack baseline therefore pays all $b=4$ fibres when $p\ge4$.

With $b\le3$ the usual run-square bound pays everything except a possible length-two, three-drop fibre. The sum at $u=0$ pays this if at most two mixed omissions do not involve $j$. If $p\ge4$, a genuine unpayable situation must therefore have exactly four j-containing omissions and three outside $j$. The three drops use three distinct j-threshold-one omissions; the first missing level $u=2$, which is strictly before its pure cap, must be blocked by the fourth j-containing omission, with threshold two. This identifies the entire layer profile: true external layers $L_0,L_1$, then one repeated shape $L_2$ at all j-levels $2,\ldots,p$. No other change is possible, because these are the only thresholds involving $j$.

## 2. Global physical-tail payment

Put $a=a_j$, $n_i=|L_i|$, and $q=\max_{i\ne j}p_i$. The single extra omitted orthant turning $L_1$ into $L_2$ has a positive threshold in some outside direction $i$: it is a mixed omission. Restrict that coordinate below its threshold, retaining every zero-level member of every nonempty $i$-fibre of $L_1$. Thus $n_2\ge n_1/(p_i+1)\ge n_1/(q+1)$.

The centroid of any true three-coordinate initial downset of roof $h$ is at most $3h/4$, by summing its three actual head inequalities. Consequently the mean weight at $j=0$ is at most $3H/4$. At $j=1$, it is at most $3(H-a)/4+a=3H/4+a/4$. On the uniform repeated long block $L_2\times[2,p]$, its mean is at most
$
 \frac34(H-pa)+\frac{p+2}{2}a = \frac34H-\frac{p-4}{4}a ,
$
since the maximal physical outside roof in $L_2$ is at most $H-pa$. Thus an explicit sufficient global payment is
$
 (p-1)(p-4)n_2\ \ge\ n_1.                                                    \tag{1}
$
Choose $j$ with maximum pure extent $p\ge6$. If some fibre failed the local case split, the preceding profile and ratio apply, with $q\le p$. Because $(p-1)(p-4)\ge p+1$ for $p\ge6$, (1) still pays it globally. Hence every pure extent in a genuine negative shape with at most seven omissions is at most five. The initial box bound is $m\le6^4=1296$.

## 3. Sharpen to m≤625

If the maximum pure extent is 5, select an axis $j$ achieving it. Same local case split: unless this already proved the centroid bound, its four mixed omissions occur at j-thresholds $1,1,1,2$. Equation (1) is enough when $n_2/n_1\ge1/4$. Consider outside coordinates of the sole stopper at level 2. In a hereditary set in a box, the probability an outside coordinate lies in its top tail is at most the uniform box tail fraction: the counts of its successive coordinate slices are nonincreasing. This remains true after fixing any independent upper-tail constraints on other coordinates, because the fibre counts in the coordinate under consideration are still nonincreasing. Hence the probability in $L_1$ of simultaneously meeting two positive outside thresholds is at most the product of their corresponding one-coordinate uniform tail fractions, each at most $5/6$. If the stopper has two or more outside coordinates, $n_2/n_1\ge1-25/36=11/36>1/4$.

If its outside support is a single axis of pure extent at most three, the one-per-fibre bound already gives $1/4$. If its outside threshold is at least two, monotone slice counts give retained fraction at least $2/6>1/4$. The only remaining possibility at $p=5$ is a pair omission at $(j=2,i=1)$ with $p_i\in\{4,5\}$. In the pair box of sizes $6,p_i+1$, that literal upper orthant removes $4p_i$ points so at most $6(p_i+1)-4p_i=2p_i+6\le16$ remain. Multiplying by the other two pure box sizes at most 6 gives $m\le576$. If the maximum pure extent is at most four, the trivial box gives $m\le5^4=625$. Therefore the unconditional necessary multiplicity bound in this narrow seven-mixed class is $m\le625$.

## 4. Relation to the other results and open inputs

The final Wilf transfer uses the already verified separately derived lower bound $H\ge6m+6$ in a negative e5 example at $m\ge31$. At most six omitted words are independently closed by the single-scanner + blocker lemma; the exactly-seven pair-only support pattern is also independently closed. This checkpoint instead bounds all arrangements of exactly seven mixed omissions, including triples or full supports, when their centroid is not already covered by the structural proofs. It leaves a concrete bounded integer-width frontier; it is not a conductor cap or a universal e5 proof.
