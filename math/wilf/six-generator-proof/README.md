# Wilf's inequality for exactly six minimal generators

This is an AI-assisted, computer-assisted proof for the fixed case of **exactly six minimal generators**, with no restriction on multiplicity or conductor. If $n$ is the number of semigroup elements strictly below the conductor $c$, the conclusion is $6n\ge c$.

| Case | Proof input |
|---|---|
| $m\le 18$ | [Eliahou's published theorem](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v27i2p15), since $6\ge m/3$. |
| $c\le 7m$ | Low-conductor certificate, using the equivalent maximum Apéry value bound $H<8m$. |
| $m\ge 19, c\ge 7m-10$ | High-conductor certificate using distinct integer Apéry costs and a capped endpoint estimate. |

The two conductor ranges overlap. The low-conductor replay compares 5,273,933 necessary terminal-count records, not individual semigroups. The full audit wrapper ran successfully after extracting a clean copy of the bundle.

**[Download the proof and replay archive](wilf-six-generator-proof-and-replay.zip).** SHA-256: `48e3ac6bbe2f53c9f4f7cca4f419d17851173840c20abb218160cc1f71288604`. Extract it and run `bash replay.sh`; the internal README describes the mathematical reductions and software requirements.

For context, [Svoray's December 2026 preprint](https://arxiv.org/abs/2612.15621) proves the four-generator case and gives an effective finiteness result in general. [Collier's preprint](https://hexagonmath.org/2612.01104v1) treats a bounded multiplicity-to-generator ratio. Neither is used here in place of the six-generator calculation. No priority claim is made. This deposit is open for independent review; it does not settle the general conjecture or classify equality.
