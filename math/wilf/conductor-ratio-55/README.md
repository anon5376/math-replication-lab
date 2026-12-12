# Wilf's inequality through conductor ratio 5.50

Let $S$ be a numerical semigroup with multiplicity $m$, conductor $c$,
embedding dimension $e$, and $n=|S\cap[0,c)|$.

**Theorem.** If $e\ge10^{150}$ and $4.7\le c/m\le5.50$, then $en\ge c$.
The endpoints are included, with no further restriction on multiplicity.

Together with the [separate bound for $c/m\le4.7$](../EFFECTIVE_CONDUCTOR_47.md),
this proves Wilf's inequality for $c\le5.50m$ at $e\ge10^{240}$.
The lower interval is not claimed at $e\ge10^{150}$. The general conjecture remains open.

The proof is a finite reduction plus exact arithmetic certificates.
The Apéry rank analysis handles all multiplicities. On the remaining
cubic and quartic cases, the reduction keeps actual parent heights,
uses the same underlying distribution for each phase constraint, and
checks complete closed covers, not a sample of semigroups.

| Closed ratio interval | Mathematical argument | Exact replay material |
| --- | --- | --- |
| 4.7–5.4 | [Main proof and definitions](base/README.md) | [Source and tapes](base/) |
| 5.4–5.406 | [Proof](extensions/5406.md) | [Exact replay pack](extensions/5406.zip) |
| 5.406–5.41 | [Proof](extensions/5410.md) | [Exact replay pack](extensions/5410.zip) |
| 5.41–5.45 | [Proof](extensions/5450.md) | [Exact replay pack](extensions/5450.zip) |
| 5.45–5.47 | [Proof](extensions/5470.md) | [Exact replay pack](extensions/5470.zip) |
| 5.47–5.478 | [Proof](extensions/5478.md) | [Exact replay pack](extensions/5478.zip) |
| 5.478–5.50 | [Proof](extensions/5500.md) | [Exact replay pack](extensions/5500.zip) |

## Reproduce the checks

Run the following from this directory with standard CPython 3.9 or later:

```sh
python3 -B replay_all.py
```

The command verifies the manifest, runs the main exact certificate, and
replays the six portable supplements. No solver, network, or third-party
package is needed. Do not disable Python assertions. Each ZIP also
contains its own proof, manifest and standalone `replay.py`.

The separate below-4.7 proof has its own verifiers, linked above.
