# Independent tail lemma: no role table is needed

Use the notation of README.md, with an actual canonical downset. Fix one
residue modulo \(g\). Its group contains exactly twelve points: the residues
formed by adding \(jg\) for \(0\le j<12\) to the chosen residue.
Since \(3\nmid g\), four points occur in each class modulo three.
Every cheap part is divisible by three. Since \(B,E\) have the same
nonzero class modulo three, the class of \(ax+by+iB+jE\) is
\(B(i+j)\bmod3\). Multiplication by \(B\) permutes the three classes.
Thus the high cells of this group, counting repeats in different fibers,
have exactly four occurrences of each total degree class \(i+j\bmod3\).

At fixed cheap exponents, the nonempty high fiber is a finite two-axis
downset, hence a Ferrers diagram: the \(j\)-th row consists of consecutive
cells starting at \(i=0\), and row lengths are nonincreasing. Its size
cannot exceed twelve, because its cells are selected words of the group
and each residue has only one word. Every nonempty diagram includes
\((0,0)\), so there are at most four nonempty diagrams by the degree-zero
tally. Their sizes add to twelve. Repetitions must be allowed, since two
distinct cheap starts can have identical high fibers. Empty fibers
contribute nothing and can be dropped. These observations alone give
an exhaustive relaxation. In particular, this proof does not need
canonical high-only pair enumeration, cyclic order computations, unit
normalization, or realizability of any diagram multiset.

At \(u=1,\ v=z\ge1\) compute \(d(z),h(z)\) as the group totals in
README.md. Each cell cost is the affine function \(i+jz\). Each
diagram's maximum is affine between consecutive intersections of
its own cell costs. A possible change has
\(z=(i-i')/(j'-j)\ge1\) with \(j'>j\); every such ratio is at most 11,
since all coordinates lie between 0 and 11. Check 1 and every such
intersection within each diagram of the multiset. The functions are
continuous at ties. Beyond the final intersection, \(d\) is affine,
so its slope is exactly \(d(13)-d(12)\). The mixed score
\(9d(z)+24z-5h(z)\) is also affine there.

The independent integer-partition recursion checks all 232 possible
nonempty diagrams with each class count at most four, all 349 unordered
multisets reaching the target, and 1,135 multiset/endpoint instances.
It gives \(d(z)\ge4\) for every \(z\ge1\), including all boundaries.
For \(z\ge12\) the mixed score is at least 336 at twelve, and has slope
at least 24. Rescaling by \(u\) proves the two claims used in Section 3
of README.md: \(d_P\ge4u\), and \(9d_P+24v-5h_P\ge336u\) if \(v\ge12u\).
The conversion to the Wilf inequality still uses the two global
cheap-axis inequalities; the diagram lemma is a local arithmetic fact.

Run this lemma independently with `python3 -I -B ferrers.py`.

