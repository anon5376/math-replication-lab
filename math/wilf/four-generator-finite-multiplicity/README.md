# An explicit finite multiplicity bound for four-generator Wilf

Any four-generator numerical semigroup violating Wilf has multiplicity at most $\binom{3{,}500{,}000{,}002}{3}$. This is not an enumeration and neither proves nor disproves Wilf for all four-generator semigroups.

1. [True physical-fibre Gibbs transport](physical-fibre.md) derives a comparison to the uniform physical simplex directly from actual fibre-head slack.
2. [Aspect-free deep signed packing](aspect-free.md) proves Wilf whenever $c+m-1\ge10^8a_{\max}$ at $e=4$, without a generator ratio restriction.
3. [Finite multiplicity reduction](finite-multiplicity.md) combines that theorem with a true fibre remainder bound for possible counterexamples.

Run `sha256sum -c SHA256SUMS` and then `for f in check_*.js; do node "$f" || exit; done`. The scripts verify arithmetic and exact structural identities. They do not enumerate the remaining semigroups.

The [quadratic conductor refinement](quadratic-conductor.md) additionally shows that any four-generator counterexample with $m\ge101$ has $c\le m^2-3m+1$.
