# A five-generator Wilf counterexample must have all five generators below the conductor

**Theorem.** If a numerical semigroup has embedding dimension five and at least one minimal generator at or above its conductor, it satisfies Wilf's inequality. This excludes the entire at-or-above-conductor branch. The all-below-conductor branch and the general conjecture remain open.

Write $m,c$ for multiplicity and conductor, $L=|S\cap[0,c)|$, and $W=5L-c$. The ordinary case has $c=m$ and $W=0$ when its embedding dimension is five. Otherwise $c>m$. Let $p$ be the number of minimal generators strictly below $c$, and let $T$ be the monoid they generate, so $m\in T$ and $S\cap[0,c)=T\cap[0,c)$. Here $1\le p\le4$. No right generator can occur beyond $c+m-1$, since such an element is $m$ plus a positive member of $S$. In $[c,c+m)$ a member is right-minimal iff it is not in $T$: any nontrivial decomposition has both summands below $c$, and no generator of $T$ is in the window. Thus exactly $D=m+p-5$ residues have their least $T$-representative $w<c+m$. Residues unrepresented in $T$ cause no problem.

## The exact rounding bound

Each of these $D$ representatives contributes $\lceil(c-w)/m\rceil$ elements to $L$, also when $w\ge c$ (then this ceiling is zero). Its exact numerator is $c-w+((w-c)\bmod m)$, with least nonnegative remainder. The remainders are distinct, hence sum to at least $D(D-1)/2$.

Choose lexicographically least minimum-weight representatives as monomials in the $p-1$ non-$m$ generators. They are a downset: every divisor of a chosen monomial is also the tie-broken minimum for its residue, as replacing a divisor by a better word would improve the original. Every divisor has weight at most the original maximum $H\le c+m-1$. On a coordinate fiber with exponents $0,\dots,k$, the total weight attributable to that coordinate equals the sum of differences between the top weight of the fiber and its individual weights. It is at most the sum of $H-w$ on that fiber. Sum over coordinates to get $\sum w\le(p-1)\sum(H-w)$, the usual [Zhai downset estimate](https://arxiv.org/abs/1111.2779). Therefore
$$
 mL\ \ge\ D\left(c-\frac{p-1}{p}(c+m-1)+\frac{D-1}{2}\right).
$$

## Elimination and exact replay

For $m\le15$, [Eliahou's theorem](https://arxiv.org/abs/1909.03699) applies since $5\ge m/3$. Assume $m\ge16$. If $p=1$, just one residue of $T=\langle m\rangle$ occurs and therefore $5=m$, impossible here. At $p=2$ the bound gives $2mW\ge(3m-15)c-15(m-3)>0$. At $p=3$, a negative margin requires
$$
 c<\frac{5(m-2)(m+5)}{4(m-5)}\le3m.
$$
Then all contributing residue words have degree at most three in the two non-$m$ generators, giving at most ten words, whereas $D=m-2\ge14$.

At $p=4$ the same bound simplifies to $4mW\ge(m-5)c-5(m^2-1)$. A negative margin requires
$$
 c<\frac{5(m^2-1)}{m-5}=5m+25+\frac{120}{m-5}.
$$
For $m\ge31$ this is less than $6m$; hence $H<c+m<7m$ and the three non-$m$ generators admit at most $\binom{9}{3}=84$ words of degree at most six. Since $D=m-1$, it follows that $m\le85$.

The standalone finite checker covers every remaining $16\le m\le85$. Put $C=\lfloor(5(m^2-1)-1)/(m-5)\rfloor$ and $H_{\max}=C+m-1$. Enumerate $m<a<b<d<C$. The weighted count of non-$m$ monomials through $H_{\max}$ must be at least $m-1$ and is nonincreasing in each weight. A safe upper bound for $d$ therefore comes from the last $(m+1,m+2,d)$ passing this test. Below that bound the checker evaluates every ordered triple, then uses literal Boolean membership through $H_{\max}$ to test primitivity and every conductor $d<c\le C$. A candidate must have $c-1\notin T$ and exactly $m-1$ members of $T$ in $[c,c+m)$. The checker tests $5|T\cap[0,c)|-c\ge0$ at every such cutoff. It does not use the two-cutoff or progression pruning.

The exact counts are 430,073 monomial-gated triples, 43,850 primitive triples with at least $m-1$ represented residues at the cap, 43,318 cores with an eligible conductor, and 54,228 eligible cutoffs. The minimum is $W=19$; for $m\ge31$ it is $88$ within this capped search. For $70\le m\le85$ a separate residue traversal of all words of degree at most six suffices: of the 229 monomial-gated triples, none has more than 40 distinct residues (at least 69 would be needed).

Run:
~~~sh
c++ -std=c++17 -O3 -Wall -Wextra -Werror verify.cpp -o /tmp/wilf-right
/tmp/wilf-right > reproduced.csv
diff -u ledger.csv reproduced.csv
~~~

The cutoff is a negative-$W$ exclusion, not a bound for the separate positive-ratio record problem.
