# Direct quadratic generator-height bounds for every negative Wilf section

**Theorem.** Let $S$ have multiplicity $m$, embedding dimension $e\ge4$, and largest and smallest nonmultiplicity generators $a_{\max},a_{\min}$. If $W=en-c<0$, then
$$
 a_{\min}<\tfrac12(e-2)m^2,\qquad
 a_{\max}<4e(e-2)m^2 .
$$
For $e=4$, more sharply $a_{\min}<m^2$, $a_{\max}<12m^2$, and if $m\ge10$ then $a_{\max}<6m^2$. Combined with the separate finite multiplicity bound this gives a fully bounded four-generator search, not a completed one.

## 1. The actual head budget is fibre weighted

Let $D$ be the genuine hereditary additive-lex Apéry section, and put $H=c+m-1$, $T=m^2(e-2)/2$. Each true $i$-fibre is a line prefix with $b+1$ words and actual head $y$ of integer weight $w(y)$. The [exact physical head identity](../four-generator-finite-multiplicity/physical-fibre.md) implies
$$
 \sum_i\sum_{\text{true }i\text{-fibres}}(b+1)\,[H-w(y)]<T .
 \tag{1}
$$
Indeed dividing the left side by $m^2$ gives the actual sum of expected normalized head slacks, equal to $W/m+(e-2)(m-1)/(2m)$. Each term is nonnegative. In particular every genuine coordinate head has integer slack $<T$, but its **weight** in (1) matters below.

Suppose for contradiction that $A:=a_{\min}\ge T$. Write $b_i$ for the pure $i$-axis radius and $c_{ij}$ for the $i$-axis radius at fixed base $e_j$ for $i\ne j$. The unit base $e_j$ is a genuine representative because $a_j$ is a minimal generator. Let $U_i=H-b_i a_i$ and $V_{ij}=H-c_{ij}a_i-a_j$ be the corresponding actual head slacks. By heredity $b_i\ge c_{ij}$. The two exact relations are
$$
 (b_i-c_{ij})a_i-a_j=V_{ij}-U_i,\qquad
 (b_j-c_{ji})a_j-a_i=V_{ji}-U_j.
$$
Both integer differences of exponents are at least one, because $a_i,a_j\ge T$ and the right sides have absolute value $<T$. If either difference were at least two, the sum of the two left sides would be at least $A\ge T$. But all four corresponding head entries are distinct as direction/fibre pairs and their unweighted slack already sums to less than $T$ by (1). Thus
$$
 c_{ij}=b_i-1,\qquad a_i-a_j=V_{ij}-U_i .
 \tag{2}
$$

All pure radii are equal. Indeed if $b_i>b_j$, then
$$
 (b_i-b_j)a_i=U_j+(b_j-1)U_i-b_j V_{ij}\le U_j+(b_j-1)U_i<T
$$
by the two weighted pure head entries and $b_j\le b_i$. This contradicts $a_i\ge T$. Denote the common radius by $R$. At the axis $i_0$ of minimum weight, $H=R A+U_{i_0}<R A+T\le(R+1)A$. Thus no actual word has degree above $R$.

Now let $y$ be an actual word of degree $r<R$. If it were a head in some direction $j$, its slack $H-w(y)$ would appear in (1). For each $i\ne i_0$, the elevated $i$-head above $e_{i_0}$ has degree $R$, and its fibre contains exactly $R$ words by (2). These head entries are distinct from the one at $y$, which has degree below $R$. Furthermore $a_i-A\le V_{i i_0}$ by (2). Hence the following would be a subset of the actual budget:
$$
 [H-w(y)]+\sum_{i\ne i_0} y_i V_{i i_0}
 \ \ge\ (R-r)A+U_{i_0}\ \ge\ T .
$$
Here $y_i\le R$ makes each term at most the corresponding head entry's full weighted charge. This contradicts (1). Therefore **no** true word below rank $R$ is an actual coordinate head. Starting from zero and extending in every direction, the true section is exactly the whole ordinary rank cap $|x|\le R$.

## 2. A genuine full rank cap of degree at least two is impossible

If $R\ge2$, put $p=\lfloor R/2\rfloor$, $q=R-p$. Any signed integer vector $z$ with total positive coordinates at most $p$ and total magnitude of negative coordinates at most $q$ gives a candidate residue. If two such signed words have the same residue, their two crossed positive/negative sums are both actual words: each has degree at most $p+q=R$. Their same residue forces literal equality, and hence the original signed vectors also equal. Thus these signed residues inject into the $m$ true classes.

But their number is
$$
 \sum_{a+b\le d}\binom{d}{a+b}\binom{a+b}{a}\binom pa\binom qb .
$$
This counts positive and negative supports and positive integer coordinates of total at most $p$ or $q$. By Vandermonde, the ordinary full-cap count is the same expression **without** $\binom{a+b}{a}$, namely $\binom{d+R}{d}$. The inequality is strict because the term $a=b=1$ is positive and $d\ge2$. Thus the signed count exceeds $m$, a contradiction. If $R=1$, then $m=e$ and the multiples of $m$ below $c$ already give $en\ge c$. The case $R=0$ has no actual minimal nonmultiplicity generator. This proves $a_{\min}<T$.

## 3. From minimum to maximum height

By the [actual long-fibre remainder lemma](README.md), if $\Gamma=a_{\max}/m\ge4e(e-1)(e-2)$ then every normalized generator exceeds $\Gamma/(2e)$ under $W<0$. Hence $a_{\max}<2e\,a_{\min}<e(e-2)m^2$ in that case. Otherwise $a_{\max}<4e(e-1)(e-2)m\le4e(e-2)m^2$ using $e\le m$.

At $e=4$ there is a sharper simple threshold. If $\Gamma\ge60$ and $\eta=a_i/m\le\Gamma/6$ for another direction, then the true mean $i$-fibre length $>H_0/2-2$ makes the true mass in fibres of length at least $H_0/3$ exceed $1/4-3/H_0\ge1/5$. The continuous remainder average on such a fibre is at least $\Gamma/6$ and the discrete mean loses at most $\eta/2$ by the same one-sided shift. Thus the actual $j$-head average for the maximum generator is $>\Gamma/60\ge1$, contrary to the strict four-generator slack budget. Therefore that branch has $a_{\max}<6a_{\min}<6m^2$. If $\Gamma<60$, then $a_{\max}<60m\le12m^2$ as $m\ge5$ in any negative four-generator case; for $m\ge10$ this also gives $a_{\max}<6m^2$.

These bounds apply to **every** counterexample and do not rely on selecting a smaller integer witness in its polyhedral cone. Together with the separate finite multiplicity bounds they give an explicit finite set of candidate generator tuples for each fixed embedding dimension. No traversal of that set is asserted.

## Exact replay

`node check_quadratic_negative_heights.js` verifies the signed-cap count, true head-budget identities, and elevated-head relations in actual Apéry sections. The fixtures are not counterexamples.

