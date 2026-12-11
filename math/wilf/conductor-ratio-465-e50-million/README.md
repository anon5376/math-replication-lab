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
    case "$cert" in *e5-95-4695-*|*e5-109-4700-*|*e5-115-4710-*|*e5-118-4715-*|*e5-122-4715-*|*e5-123-4715-*|*e5-*-4720-*) continue ;; esac
    python3 -I -B "$cert" || exit 1
done
```
The certificate inventory and its correspondence with the analytic proof are in the [coverage chapter](proof-phases-and-coverage.md).

## Same-threshold extension through 4.675m

The verified [cumulative addendum](addendum-4675.md) proves the larger bound $c\le4.675m$ for the same $e\ge50{,}000{,}000$ and all multiplicities. The replay command above also covers its ten extra certificates.
 
## Same-threshold extension through 4.68m

The [next verified addendum](addendum-468.md) extends the result to $c\le4.68m$ at the same embedding threshold and all multiplicities. The replay command includes its ten new certificates.

## Same-threshold extension through 4.700m

- [4.685m extension](addendum-4685.md)
- [4.69m extension](addendum-469.md)
- [4.695m extension](addendum-4695.md)
- [4.700m extension](addendum-4700.md)

The same embedding threshold of 50 million and the absence of a multiplicity restriction are unchanged. The replay command includes the additional exact certificates.
The core drivers for 4.695 and 4.700 need the explicit argument lists in their linked addenda. SciPy is used only to propose entropy probes; every accepted check uses the rational test.

## Extension through 4.710m

The [4.710m extension](addendum-4710.md) preserves the threshold of 50 million generators and has no multiplicity restriction. Run the six explicit argument lists in that addendum for the 4.710 core file.

## Extension through 4.715m

The [4.715m extension](addendum-4715.md) still applies for at least 50 million minimal generators, with no multiplicity restriction. Its physical pencil and two core drivers need the explicit arguments in that addendum.

See the [joint omitted-row debit](prefix-omission-reserve.md) for the explicit reserve check shared by the 4.710m and 4.715m phase tallies.

## Extension through 4.720m

The [4.720m extension](addendum-4720.md) holds for at least 50 million minimal generators, with no multiplicity restriction. Use the replay commands in that addendum for its 11 certificates.

## Same-threshold extension through 4.725m

The [4.725 addendum](addendum-4725.md) proves `c ≤ 4.725m` for the same `e ≥ 50,000,000`, at every multiplicity. The new case is the intermediate quartic conductor interval. Its [pinned replay manifest](certificates/q725-replay.json) and [replay driver](certificates/q725-replay.py) preserve the actual physical-strip comparisons.

```sh
python3 -I -B certificates/q725-replay.py
```
