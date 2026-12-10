# The seven-mixed-omission pure pair pattern also satisfies five-generator Wilf

## 1. Input and shape

Suppose for contradiction an actual negative $e=5$ semigroup has $m\ge31$ and exactly seven mixed omissions all on two coordinates. By the earlier actual K4 necessity its distinct support pairs form K4; hence one pair $A,B$ has two incomparable omitted words and the other five pairs have one each. Call the remaining directions $C,D$, whose membership counts are three, while $A,B$ have membership counts four.

The preceding proof of the seven-omission necessity shows the following local fact independent of the **total** omission count: a scanner with at most three j-containing omissions pays each fibre by the actual run-square bound, apart from a possible length-two fibre with three drops. If exactly three omissions involve $j$, all three then have j-threshold one and are blocked at the fixed actual outside word; hence that fibre ends only at the pure cap of $j$, of extent one. In particular if either $C,D$ has pure extent at least two, it is a good global scanner and the negative case is excluded. Assume both pure extents equal one.

The $C,D$ pair omission is then the unit pair, so the section splits into the planar $A,B$ basal shape $E$ at $C=D=0$, and two layers $E_C,E_D$ at just one of $C,D$ equal to one. The latter layers are subsets of $E$ formed by separately truncating both high-axis caps via the corresponding pair omissions. In particular $|E_C|,|E_D|\le p_A p_B$, since each omitted exponent in a high direction is at most its own old pure extent $p_A$ or $p_B$.

## 2. Any direction of pure extent at least four forces both low layers to be zero on it, or is a good scanner

Let $B$ be such a direction. On any true B-fibre at most four internal head drops occur, one per distinct B-containing omission. For zero to three drops the earlier run-square proof works apart from the length-two three-drop case. For four drops, all four B-containing omissions are blocked at the fixed outside word, so the fibre extends to the pure cap and has length $\ell=p_B+1\ge5$. The baseline sum of squared run lengths is then sufficient: for $\ell\ge6$ the integer three-run-count Cauchy bound gives $S\ge(4/3)\ell^2$, and at $\ell=5$ the possible run counts up to permutation are $(5,1,1),(4,2,1),(3,3,1),(3,2,2)$ with minimum square sums 55,45,43,35, all at least 35. Thus the only possible unpaid fibre is of length two with exactly three drops.

At $B=0$, if some pair of other actual heads can be jointly extended, its slack pays the entire length-two fibre. Otherwise, as in the general blocker-pair lemma, all three mixed omissions outside B must forbid different head pairs. They are the $A,C$, $A,D$, and $C,D$ omissions. In particular $C=D=0$ at the fixed word (or the $C,D$ omission cannot forbid their pair), and its $A$-coordinate is below both other outside thresholds. The omitted $B,C$ and $B,D$ words cannot stop the actual B-fibre, since $C=D=0$. They also have to be the two drop witnesses for the C-head and the D-head, respectively. Consequently each has B-threshold one. This forces $B=0$ in both low layers globally.

One of the two $A,B$ omissions supplies the third drop witness, hence has B-threshold one; the other has to stop the actual B-fibre at B=2 (since $p_B\ge4$), and hence has B-threshold two. In the $A,B$ plane they are $(r,2),(r',1)$, with $1\le r<r'\le p_A$. Incomparability gives the strict A-threshold order.

Thus if a large B-direction does not already give the desired combined head-slack bound, both $E_C,E_D$ are one-dimensional in $A$, with at most $p_A+1$ points each, and the basal plane is one rectangle $0\le A<r,\ 0\le B\le p_B$ plus a short fringe.

## 3. Exact weighted caps in all remaining cases

If both high axes have pure extents at least four, apply the preceding scanner dichotomy to both. Either one excursion already proves the centroid bound, or both low layers are singletons. A two-axis hereditary downset of true roof at most $H$ has mean at most $2H/3$ by the two physical head expectations. Counting the two low singletons at most $H$ each, $\bar w\le (2m+2)H/(3m)<3H/4$ for $m\ge31$.

If $p_B\ge4$ and $p_A\le3$, in the nontrivial branch above the high plane fringe has
$
 2(r'-r)+(p_A-r'+1)=p_A+r'-2r+1\le5
$
points (B=0,1 on $r\le A<r'$, only B=0 further right). Both low layers have size at most four. The basal rectangle has mean at most $H/2$ by its true roof and exact box centroid. There are at most 13 exceptions of weight at most $H$. Hence $\bar w\le (1/2+13/(2m))H<3H/4$ for $m\ge31$. The reversed situation is symmetric.

If both high extents are at most three, the two incomparable high-high omissions remove at least three points from their pure rectangle. Thus
$
 m\le(p_A+1)(p_B+1)-3+2p_Ap_B\le31.
$
The only remaining cardinal case reaches all inequalities with $m=31,\ p_A=p_B=3$; the two cut words are $(2,3),(3,2)$, and both low layers are $[0,2]^2$. Write $B_0=a_A+a_B$ for the sum of the physical high generators. The literal total weight is $34B_0+9(a_C+a_D)$: each high coordinate sum is 16 in the basal 13-point set and 9 in each low nine-point box. Both low roofs give $H\ge2B_0+a_C,2B_0+a_D$. Therefore $\bar w\le(18H-2B_0)/31<3H/4$.

All cases give the physical centroid bound, incompatible with negative Wilf by the earlier physical conductor cutoff. The proof uses the actual other-head positions and the actual high-high cut words, not a hypothetical reflection pairing on arbitrary low shapes.

## Scope

This does not eliminate seven mixed omissions with triples or a full-support omitted word. No actual residue coverage with the last 31-point formal shape was assumed or asserted. No current computation is needed for the inequalities.
