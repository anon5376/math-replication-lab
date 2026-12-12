# Anchor-last subgroup of index four at multiplicity 44

Take a genuine five-generated semigroup of multiplicity 44 whose smallest non-multiplicity primitive has gcd 4 with 44 and whose three smallest non-multiplicity primitives generate the residue subgroup of multiples of 4. The last primitive is consequently odd and is the only one outside that subgroup. This is a strict subcase of composite anchor-last, not every gcd-4 case.

Divide actual costs by the anchor cost, making its virtual cost 1. The three cheap costs are at most 1. They give three distinct nonzero residues in the subgroup of size 11. In all 120 choices of three distinct nonzero residues in that subgroup the exact cyclic first-arrival diameter is at most 4; the companion replay checks this entire count. Therefore the weighted cheap-subgroup maximum $D_H\le4$.

Projection onto the quotient of order 4 fixes the anchor count modulo 4. If a word uses four extra anchors, their subgroup residue can be replaced by a cheap word of cost at most 4. Thus in the quotient class with digit $t\in\{0,1,2,3\}$, each distance is exactly $t$ plus the appropriate cheap-subgroup label. This handles cost ties as well. Write $S_H$ for the cheap-subgroup label mass. The full virtual maximum is $D_H+3$ and mass is $4S_H+66$. Since one subgroup label is zero, $S_H\le10D_H$, and
$$
\rho\ \ge\ \frac{9/2-(6/11)D_H}{3+D_H}\ \ge\ \frac{51}{154}.
$$
The exact physical compact audit for cheapest gcd 4 gives $C\ge231$. Because $W=\rho C-129/2$, this proves $W\ge12$ for the whole subcase. No assertion is made about unrelated composite rank cases or all of m44. There are 792 normalized marked assignments in this subcase, not a count of actual semigroups.

The exact implementation and example $\langle44,48,52,56,89\rangle$ are in `wilf-m44-e5-anchor-last-g4-20261211.mjs`. Source SHA-256 `44c1eb708f312bb09d9237c00fa6536d084cdc84ddaeab23010a76ef85bc8fdf`.
