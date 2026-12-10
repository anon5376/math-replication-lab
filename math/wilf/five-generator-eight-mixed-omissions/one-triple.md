# Seven mixed omissions, one triple and six pairs: exact closure

## 1. Scanner input and membership count

Use the prior single-scanner equality $3H-4\bar w$ and the genuine drop/blocker lemma. For a negative candidate with seven omissions, membership counts must be in $\{3,4,5\}$. A count-three direction must have extent one and all its three centered thresholds one to be potentially unpaid. A count-five direction must have extent two. An axis of count four has three outside omissions; to remain unpaid they must obstruct all three other-head pairs at level zero. If these outside omissions are pair-supported, they have exactly the distinct three triangle supports on the other axes. A count-four axis with pure extent $p\ge4$ can fail only on a length-two, three-break fibre, where its j-containing threshold multiset is $1,1,1,2$, with the unique threshold-two omission the stopper.

For these seven omissions total support incidence is 15. The possible count profiles in $\{3,4,5\}$ are $(4,4,4,3)$ and $(5,4,3,3)$.

## 2. Count profile (4,4,4,3)

Call the count-three axis D. If D were in the triple, two of the three count-four axes would also be in it. Their three complementary outside pairs in each case have to form their complement triangles. The union alone supplies three distinct pair neighbors to D, but D would have pair degree two since it also belongs to the triple. Thus the triple contains precisely the other axes A,B,C. The complement triangles for those three scanners imply all six distinct pair supports.

If any of A,B,C has pure extent at least four, on its putatively unpaid length-two fibre the actual D-coordinate is zero, since the outside D-pairs need two blockers (threshold one in D). Its own pair with D therefore has j-threshold one and causes the D-head drop. Among the other centered terms, the unique stopper is either the triple itself with j-threshold two, or a pair $j,i$ with j-threshold two, while the triple with j-threshold one cuts the actual $i$-head at level one. In this last case $x_i\ge s_{ji}^i\ge1$ from the stopper and $x_i<z_i$ from the triple's unique blocker, so the triple's $i$-threshold is at least two.

There cannot be two high-extent axes with pure extent at least four in an unclosed shape. If both stop via the triple, their pair thresholds are both one and dominate the triple word. If both stop via a pair, neither can target the other since the latter's triple coordinate is one. Again their connecting pair thresholds would both be one and dominate the triple. If one stops via the triple, say i, and the other uses a pair, say j, then the latter's stopper must target i to avoid the same domination. But the true outside x of the latter then has $x_i\ge1$ to stop at two, while its outside pair $i,k$ (the remaining triple axis k) has i-threshold one due to the former scanner, so $x_i<1$ for its required outside two-blocker obstruction. Contradiction.

If the sole large extent is $p\ge5$, the true outside 3-axis widths are at most three, so the repeated-tail criterion $(p-1)(p-4)|L_2|\ge|L_1|$ holds by $|L_2|\ge|L_1|/4$, proving the centroid bound. It remains to enumerate widths $(p_A,p_B,p_C,1)$, with the first three sorted, at most one of them 4, and its j-threshold restrictions above if 4.

## 3. Count profile (5,4,3,3)

Use A (count five, pure width two), B (count four, width $p$), and C,D (count three, pure widths one). The literal size-one low thresholds on any pair using those axes make repeated pair supports with them impossible.

**Triple contains B.** The complementary triangle A,C,D consists of exactly the three outside pair words required for B to be unpaid. If the triple did not include A, five pair incidences on A would force three repeated A,B words (only two of A's neighbors come from the outside triangle). Impossible: its pure extent is two, so incomparable A,B cuts have at most two distinct A-thresholds. Thus the triple is ABC after interchanging C,D. The pair supports are $AC,AD,CD,AB,AB,BD$: the low C degree already fills from its two outside triangle edges plus the triple, and D needs just one additional centered pair edge BD.

If $p\ge4$ and B remains unclosed, on a bad length-two true B-fibre $C=D=0$ from the outside pair CD. The triple must supply the C-head drop and BD the D-head drop; the two AB words supply the A-head drop and stopping threshold. Their actual thresholds are $(A=2,B=1),(A=1,B=2)$, by incomparability. Hence $x_A=1$, and the outside AC and AD thresholds on A are both two (each must exceed $x_A$). T has thresholds A=1,B=1,C=1 because it gives the remaining level-one drop. BD's B-threshold is one. Consequently the shape consists of a true rectangle at $A=D=0$ with $0\le B\le p,\ 0\le C\le1$, plus six words off it: the basal A=1 sector has two words, A=2 has one; the C-layer at A=1 has one; the D-layer has two. The rectangle mean is at most $H/2$, and the six exceptions weigh at most $H$ each, proving $\bar w\le H/2+3H/m<3H/4$ at $m\ge31$.

**Triple omits B.** Then the triple is ACD and the pair supports are $AB,AB,BC,BD,AC,AD$: four pair incidences on B force the repeated pair AB (all remaining pairs use a width-one axis), which must occur exactly twice by $p_A=2$. The remaining pair degrees force AC,AD. If $p\ge4$ and B remains unclosed, the three level-one drops come from BC,BD and one AB; the stopper is the other AB, with thresholds again $(A=2,B=1),(A=1,B=2)$. At the actual outside word A=1,C=D=0, the outside pair AC and AD each need both coordinates below threshold, forcing their A-thresholds two. The outside triple is assigned the third blocker pair C,D and requires A=1, so that triple's threshold on A is one. The shape then consists of the long pure B axis plus eight exceptions: the outside B=0 shape has eight words, one already on that pure axis, and B=1 adds one off-axis word. The mean is at most $H/2+4H/m<3H/4$ at $m\ge31$.

In either branch no $p\ge4$ is left. The small remainder has the two explicit pair/support patterns, pure widths $(2,p,1,1)$ with $p\le3$.

## 4. Exact all-small-profile check

For each remaining extent/support tuple, enumerate actual omitted exponents with minimality (none of the specified pair terms divides the specified triple word), and for repeated pairs require the two cuts incomparable. Count the literal downset after excluding their upper orthants, and discard $|D|<31$. For all other profiles, compute its exact cardinality $m$, coordinate totals $S$, and maximal corners. Check the exact rational dual at all nonnegative normalized weights $w$: a nonnegative combination of actual roof rows and negative coordinate unit rows giving $4S$, with RHS at most $3m$, certifies $\bar w\le3H/4$. Candidate rows found by the float LP are only a speed hint; acceptance is exact fourth-order Cramer determinants, including exact coefficient signs, vector sum and bound. Number-integer operations are bounded by the tiny 4-axis p≤4 literal boxes.

Results:
- $(4,4,4,3)$ case: 64,799 formal shapes; 15,077 cardinal below 31; 49,722 exact certificates, none unresolved.
- $(5,4,3,3)$ first case: 34 formal small profiles, all cardinal below 31.
- $(5,4,3,3)$ second case: 31 formal small profiles, all cardinal below 31.

Total 64,864, with 15,142 below 31 and 49,722 certifying. No cyclic realization was assumed for formal profiles. The highest approximate observed ratio $0.70122\ldots$ is only a diagnostic, not a proof premise. The earlier physical $W<0\Rightarrow H\ge6m+6$ transfers this centroid bound to the Wilf claim.

Reproduce with `node one-triple.js`.
