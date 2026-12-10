# Wilf's inequality for c ≤ 4.65m at embedding dimension at least 50 million

Let $m$, $e$, and $c$ be the multiplicity, embedding dimension, and conductor of a numerical semigroup $S$, and let $n=|S\cap[0,c)|$. This proof establishes
$$
 e\ge 50{,}000{,}000,\qquad c\le \frac{93}{20}m
 \quad\Longrightarrow\quad en\ge c .
$$
There is no multiplicity restriction. The general Wilf conjecture is not proved here.

The proof uses canonical Apéry words of the appropriate degree. The main quartic estimate counts actual earlier parents and puts the first-slot failures in a literal smaller low shelf. Fourier certificates apply only to probability measures arising from the actual accepted and rejected label events.

- [Actual ranks and cubic closure](proof-ranks-and-cubic.md)
- [Real quartic shelves and tall height](proof-quartic-real.md)
- [Positive phase laws and closure of the conductor ranges](proof-phases-and-coverage.md)

## Replay

From this directory, run the standalone certificates with Python 3, with assertions enabled:
```sh
for cert in certificates/e5-*.py; do
    python3 -I -B "$cert" || exit 1
done
```
The certificate inventory and its correspondence with the analytic proof are in the [coverage chapter](proof-phases-and-coverage.md).

## Same-threshold extension through 4.675m

The verified [cumulative addendum](addendum-4675.md) proves the larger bound $c\le4.675m$ for the same $e\ge50{,}000{,}000$ and all multiplicities. The replay command above also covers its ten extra certificates.
 
## Same-threshold extension through 4.68m

The [next verified addendum](addendum-468.md) extends the result to $c\le4.68m$ at the same embedding threshold and all multiplicities. The replay command includes its ten new certificates.
