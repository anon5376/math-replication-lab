# Wilf's inequality at half the previous explicit threshold

**Theorem.** Let $S$ be a numerical semigroup with embedding dimension $e$, multiplicity $m$, conductor $c$, and $n=|S\cap[0,c)|$. If $e\ge5\cdot10^{10}$ and $c\le(241/50)m$, then $en\ge c$, for every multiplicity.

This is an extension of the [E11 proof](../conductor-ratio-482-e11/README.md). It reuses the analytic construction of canonical Apéry words, true prefix/rejection measures, tall marks and finite reciprocal scores. The numerical hypotheses are checked here at the smaller cutoff. The main new ingredient for the tight late chart is that an outlying parent's *literal below-conductor extensions* cannot contribute to its selected top score; an exact lower bound on their discarded average is available.

- [Changed analytic estimates and exact assembly](extension-proof.md).
- [Certificate and completeness map](completeness.md).
- [26 exact certificate files](certificates/).

The separate [all-conductor small-multiplicity theorem](https://github.com/anon5376/math-replication-lab/blob/4d0d686f8750f7976e07ab513093a7f746a3b653/math/wilf/STRONGER_CUBIC_BOUND.md) is pinned at its source. The earlier analytic proof is in the accompanying E11 directory. All arithmetic needed here, including the copied unchanged input checks, is in this extension's `certificates/` directory; those scripts do not load files from the earlier proof.

Run the Python 3 standard-library checks without `-O`. The exact programs verify numerical inequalities on explicit support regions. The analytic reductions are necessary to connect those regions to a numerical semigroup.

This theorem does not address conductors above $4.82m$ or unrestricted Wilf.
