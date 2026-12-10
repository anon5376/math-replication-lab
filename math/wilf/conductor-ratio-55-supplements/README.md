# Exact Wilf supplements: 5.500 to 5.565

Let $m$ be the multiplicity, $e$ the embedding dimension, $c$ the
conductor, and $n=|S\cap[0,c)|$ for a numerical semigroup $S$.

**New range.** The adjacent closed intervals below prove $en\ge c$
for $e\ge10^{150}$ and $5.500\le c/m\le 5.565$, with no
multiplicity restriction. Joined to the [earlier bound](../conductor-ratio-55/README.md),
this gives $en\ge c$ for $e\ge10^{240}$ and $c\le 5.565m$.
The lower embedding-dimension threshold is for the listed intervals,
not for the entire range down to zero. This is not a proof of Wilf's
conjecture in general.

Each archive contains the written proof, common lemmas, exact arithmetic
checks, and a certificate for the parent-type case analysis. The proof
keeps the true conditional incidences when comparing accepted and
rejected immediate extensions; independence is used only for the
explicit comparison laws. The verifiers require no optimization solver. Some archives use NumPy for vectorized integer arithmetic; see each archive's README.

| Closed interval for $c/m$ | Proof and verifier |
|---|---|
| 5.500–5.510 | [5510](packets/wilf-5510.zip) |
| 5.510–5.515 | [5515](packets/wilf-5515.zip) |
| 5.515–5.525 | [5525](packets/wilf-5525.zip) |
| 5.525–5.530 | [5530](packets/wilf-5530.zip) |
| 5.530–5.536 | [5536](packets/wilf-5536.zip) |
| 5.536–5.537 | [5537](packets/wilf-5537.zip) |
| 5.537–5.538 | [5538](packets/wilf-5538.zip) |
| 5.538–5.539 | [5539](packets/wilf-5539.zip) |
| 5.539–5.540 | [5540](packets/wilf-5540.zip) |
| 5.540–5.541 | [5541](packets/wilf-5541.zip) |
| 5.541–5.542 | [5542](packets/wilf-5542.zip) |
| 5.542–5.543 | [5543](packets/wilf-5543.zip) |
| 5.543–5.544 | [5544](packets/wilf-5544.zip) |
| 5.544–5.545 | [5545](packets/wilf-5545.zip) |
| 5.545–5.546 | [5546](packets/wilf-5546.zip) |
| 5.546–5.547 | [5547](packets/wilf-5547.zip) |
| 5.547–5.550 | [5550](packets/wilf-5550.zip) |
| 5.550–5.552 | [5552](packets/wilf-5552.zip) |
| 5.552–5.555 | [5555](packets/wilf-5555.zip) |
| 5.555–5.560 | [5560](packets/wilf-5560.zip) |
| 5.560–5.561 | [5561](packets/wilf-5561.zip) |
| 5.561–5.562 | [5562](packets/wilf-5562.zip) |
| 5.562–5.563 | [5563](packets/wilf-5563.zip) |
| 5.563–5.564 | [5564](packets/wilf-5564.zip) |
| 5.564–5.565 | [5565](packets/wilf-5565.zip) |

To replay an interval, download and extract its archive, then run
`python3 -B replay.py` from the extracted directory using CPython with
assertions enabled (do not use `-O`). Both endpoints are included.
Archive integrity hashes are in [SHA256SUMS](SHA256SUMS).
