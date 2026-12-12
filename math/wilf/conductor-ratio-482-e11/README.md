# Wilf's inequality through conductor ratio $241/50$

**Theorem.** Let $S$ be a numerical semigroup with embedding dimension $e$, multiplicity $m$, conductor $c$, and $n=|S\cap[0,c)|$. If $e\ge 10^{11}$ and $c\le(241/50)m$, then $en\ge c$. There is no restriction on the multiplicity.

The proof pairs a semigroup reduction with finite rational certificates. The certificates verify inequalities for explicit scalar, angular, and marked-score regions; they do not enumerate semigroups. Neither part alone proves the theorem.

1. [Canonical words, rank reduction, and genuine positive measures](proof-rank.md).
2. [Cubic scale and the depth-four argument](proof-cubic.md).
3. [Quartic marks, literal shelves, and finite score transfers](proof-quartic.md).
4. [Phase exclusion and the exact final covers](proof-phases.md).

The only separate result about Wilf's inequality used is the [all-conductor cubic multiplicity theorem](https://github.com/anon5376/math-replication-lab/blob/4d0d686f8750f7976e07ab513093a7f746a3b653/math/wilf/STRONGER_CUBIC_BOUND.md), pinned to its source commit. Standard shadow, sumset, entropy, and moment inequalities are used in the chapters.

The numbered Python 3 files under [certificates](certificates/) use the standard library. Run without `-O` because the checks use assertions. The [interval-cover verifier](certificates/25-rational-cover.py) checks the closed seams; the chapter links identify the separate inequalities needed on each side. Floating-point proposals in the phase verifiers are not certificates: acceptance uses outward rational estimates, exact residual checks, and rational arithmetic.

This theorem does not decide conductors above $4.82m$ or the unrestricted Wilf conjecture.
