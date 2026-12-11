# Offline replay, negative remainder fifteen

Read PROOF.md for the exact physical hypotheses, seam table and counts. Standard Node.js suffices; no network or other files are required.

- `sha256sum -c SHA256SUMS` or `node run.js --hashes` verifies the bytes.
- `node run.js --controls` rechecks actual primitive atoms, literal original graphs/previous-period gaps, the mandatory third wind, and both true physical forward branches. It also runs the exact generalized origin labels used in the proof.
- `node run.js --frontier` checks all boxed physical counts and five disjoint clipping stages.
- `node run.js --r4` replays the complete finite aspect-four branch in five batches. To replay one independently use `node r4-direct.js lo hi` with the endpoints in expected.json.
- `node run.js --aspect R` replays a single required nonempty residual aspect and its independent original audit; see expected.json.
- `node run.js --ideal` replays all common and strengthened rational ideal segments.
- `node run.js --full` runs all stages and all exact residual aspects. The full replay takes substantial time.