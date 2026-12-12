# An exact Wilf interval: 47/10 to 27/5

Let $S$ be a numerical semigroup of multiplicity $m$, conductor $c$,
embedding dimension $e$, and $n=|S\cap[0,c)|$.

**Theorem.** If $e\ge10^{150}$ and $47/10\le c/m\le27/5$, then $en\ge c$.
Both endpoints are included. There is no restriction on $m$ other than
those in the statement.

This is a computation-backed sufficient condition, not a proof of the
general conjecture. This bundle makes no claim below $c/m=47/10$ at
$e\ge10^{150}$. The separately established $c\le4.7m$ result requires
$e\ge10^{240}$ and is not replayed here; combining theorem statements
at that larger threshold gives $c\le5.4m$.

## Read the proof

| Step | Proof | What the step proves |
| --- | --- | --- |
| 1 | [Canonical Apéry words and rank reductions](proof/01-apery-rank.md) | No ranks are presumed absent; only a near-full cubic or quartic family can survive. |
| 2 | [Finite cubic obstruction](proof/02-cubic.md) | Both seed cases fail, with the true grid clipped at $Q=5$. |
| 3 | [Quartic parent bounds and harmonic gates](proof/03-quartic.md) | Exact structural and phase constraints on the same selected family. |
| 4 | [Typed parent graph and certificates](proof/04-parent-graph.md) | Fixed parent deficits give a necessary linear relaxation; exact arithmetic excludes it on the whole closed band. |

Proof 1 includes the common elementary growth inequality, the strengthened
first shadow, the rank-five weighted window obstruction, and carry for low
ranks. Proof 3 gives the complex-enclosure arithmetic used in its two
phase gates. No text outside these files is needed for the interval
argument. The numerical scripts check the stated rational inequalities
and continuous parameter covers, not the validity of the preceding
mathematical reductions.

## Reproduce the certificate

From this directory, with a standard CPython 3.9 or later:

```sh
python3 -B replay.py
```

No setup, solver, network, or package installation is needed. Do not use
Python's $-O$ switch or set an optimization environment flag: the verifier
uses assertions. Do not use the arithmetic-only mode to substantiate the
whole interval. The terminal success message is
`PASS: complete exact Wilf band Q in [47/10,27/5] at e >= 10^150.`


The arithmetic stage checks the 51 positive rank-five Bernstein coefficients,
the finite error envelopes, 265 clipped cubic bins, the 731-box linked
cubic proof, a 240,501-box structural quartic cover and its two below-five
extensions (5,949 and 431 boxes), and the strict phase gates. The graph
stage checks the following complete closed intervals independently:

| $Q=c/m$ | Frontier tasks | Visited boxes | Rejected leaves | Maximum depth |
| --- | ---: | ---: | ---: | ---: |
| $[4.7,4.85]$ | 153 | 920 | 461 | 18 |
| $[4.85,5]$ | 186 | 1,560 | 781 | 19 |
| $[5,5.05]$ | 199 | 1,710 | 856 | 21 |
| $[5.05,5.25]$ | 251 | 3,524 | 1,763 | 24 |
| $[5.25,5.35]$ | 266 | 4,596 | 2,299 | 24 |
| $[5.35,5.395]$ | 263 | 4,258 | 2,130 | 24 |
| $[5.395,5.4]$ | 258 | 3,884 | 1,943 | 23 |
| **Total** | **1,576** | **20,452** | **10,233** | **24** |

The arithmetic used for acceptance is rational, via Python integers and
`fractions.Fraction`. The phase code uses floating guesses only for
rational complex fourth-root proposals; a rational residual and branch
check certifies every proposal, and a uniform analytic derivative bound
fills all arcs between samples. Decimal outputs are diagnostics. The
graph proof reconstructs its boxes and rejects a leaf only by a necessary
linked inequality or a strictly positive rational dual gap, not by a
solver result or sampled parameter point. The depth and leaf counts are
consistency checks, not proof substitutes.

`SHA256SUMS` covers all release inputs. The seven compressed tapes are
named in [data/packets.json](data/packets.json), with their compressed and
decoded SHA-256s. Tape version, strict integer decoding, and mathematical
trust boundary are specified in [the graph proof](proof/04-parent-graph.md).
