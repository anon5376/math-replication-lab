# Explicit bounded height witnesses at a fixed multiplicity

**Claim.** For any fixed $m,e=d+1$, if a Wilf counterexample of multiplicity $m$ and embedding dimension $e$ exists, there is one with every nonmultiplicity generator
$$
 a_i\le e\,d!\,m^{d+1}(m+1)+m-1.
 \tag{1}
$$
For $e=4$, this is $24m^4(m+1)+m-1$. The witness may be a different semigroup; this is not a claim that a given negative semigroup has bounded conductor.

## 1. Exact integer polyhedron for one finite set of choices

Choose distinct nonzero residues $\rho_i$ modulo $m$ with $\gcd(m,\rho_1,\ldots,\rho_d)=1$, and write $a_i=mq_i+\rho_i$ with integers $q_i\ge1$. Every actual minimal nonmultiplicity list has these properties: two in the same residue would make the larger decomposable using copies of $m$. The positive residues reach all classes because they generate the finite cyclic group.

A minimum Apéry representative has a count word of total length at most $m-1$. Otherwise any ordering of its occurrences gives a repeated residue among its partial sums; deleting the intervening positive-weight cycle gives a strictly lighter word in the same residue. Thus for residue $r$ it suffices to consider the finite set $\mathcal C_r$ of count words of length at most $m-1$ with $\rho\cdot x\equiv r\pmod m$. Set
$$
 \ell_r(x)=(\rho\cdot x-r)/m \in[0,m-2]\cap\mathbf Z,\qquad
 a\cdot x=m(q\cdot x+\ell_r(x))+r .
$$
Nonnegativity follows from the chosen representative $0\le r<m$ and congruence; the upper bound uses $|\rho\cdot x|\le(m-1)^2$.

Choose one $x_r\in\mathcal C_r$ per residue and a residue $r_*$ for the largest Apéry weight. Insist $x_{\rho_i}=e_i$ for each primitive generator. To ensure these choices are the genuine minima with the chosen additive lexicographic tie rule, impose
$$
 q\cdot(x_r-y)\le
 \ell_r(y)-\ell_r(x_r)-1_{\{y\ {\rm earlier\ than}\ x_r\}}
 \qquad(y\ne x_r,\ y\in\mathcal C_r).
$$
At $r=\rho_i$ make **every** comparison against $y\ne e_i$ strict, not just the earlier ties. This is essential: an equal-weight decomposition using other generators could be lexicographically later but still make $a_i$ nonminimal. Conversely, any nonminimal proposed generator has a representing word (apart from copies of $m$) of weight at most $a_i$ in its residue, excluding its own unit word. Deleting positive residue cycles cannot produce that unit word without forcing the original cost above $a_i$. Thus these strict comparisons exactly ensure the intended embedding dimension.

The constraints making $r_*$ a maximum are
$$
 q\cdot(x_r-x_{r_*})\le
 \ell_{r_*}(x_{r_*})-\ell_r(x_r)+\lfloor(r_*-r)/m\rfloor.
$$
All rows so far, including $q_i\ge1$, have every coefficient and right side bounded in absolute value by $m$.

Finally set
$$
 c=m(q\cdot x_{r_*}+\ell_{r_*}(x_{r_*}))+r_*-m+1,\qquad
 g=\sum_r(q\cdot x_r+\ell_r(x_r)).
$$
These are the exact conductor and genus from the true Apéry set. Impose the single final row $W=d c-e g\le-1$. Its coefficient $i$ is $d m x_{r_*,i}-e\sum_r x_{r,i}$, of absolute value at most $em^2$. Its constant term has absolute value strictly below $em^2$ by the bounds on $\ell_r$ and $0\le r_*<m$, so the right side also has absolute value at most $em^2$. Thus just **one** row has entries bounded by $em^2$ in place of $m$. This polyhedron is an equivalence: integer feasibility gives a genuine counterexample with these choices, and every actual counterexample chooses one of these finite systems.

## 2. Bound one integer witness, not all conductors

Because $q_i\ge1$, the feasible real polyhedron is pointed and its recession cone has only nonnegative directions. Every point is a convex combination of vertices plus a nonnegative combination of extreme recession rays. One way to see this decomposition is to homogenize to the pointed cone in variables $(t,q)$ with $t\ge0$ and $Aq\le bt$, then slice it by the compact section $t+\sum_iq_i=1$. Rays with positive $t$ normalize to vertices of the original polyhedron and those with $t=0$ are recession rays.

By Cramer's rule and the row bounds above, each vertex coordinate is at most $V=e\,d!\,m^{d+1}$ in absolute value. Indeed a determinant has at most one row with entry bound $em^2$ and the other $d-1$ rows have bound $m$; its nonzero integer denominator is at least one. For the same reason a primitive integer vector along any extreme recession ray has coordinate magnitude at most $R=e(d-1)!\,m^d$ by its cofactor formula, with $d-1$ independent active homogeneous rows. The bound is also valid if the Wilf row is not among those active rows.

Take an actual integer feasible $q$. Express its recession portion by at most $d$ primitive rays (conic Carathéodory, or remove linearly dependent rays). Subtract the integer part of each nonnegative ray coefficient times that integral ray. The resulting point is still integral and feasible: the same convex combination of vertices and the nonnegative fractional ray coefficients give it. Its coordinates are at most $V+dR=e\,d!\,m^d(m+1)$. Substituting into $a_i=mq_i+\rho_i$ proves (1). This preserves the chosen primitive generators, lex minima, and exact strict negative Wilf row.

Together with the [explicit multiplicity upper bounds](README.md) (and the [four-generator bound](../four-generator-finite-multiplicity/README.md)), this makes each fixed embedding dimension $e\ge4$ an explicitly finite search: all $m$ in that bound and all primitive residue lists and bounded witness heights at each $m$. The proof establishes no computational exclusion or practical time bound for that immense search.

## Exact replay

`node check_fixed_m_height_rows.js` checks actual residue minima, the linear inequalities and margins, and a decomposable equal-weight tie. The bounded witness conclusion uses the vertex-ray argument above, not finite sampling.

