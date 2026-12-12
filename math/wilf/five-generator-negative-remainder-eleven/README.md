# Offline replay, negative remainder eleven

Read PROOF.md for the exact source hypotheses, seam table and disjoint counts. Standard Node.js suffices; no network access or other files are required.

- Verify bytes: `sha256sum -c SHA256SUMS` or `node run.js --hashes`.
- `node run.js --controls` checks actual primitive original and quotient atoms, independent original graph/gap controls, real B fillers and second winds, exact-priced forward branch changes and the large-R literal heads.
- `node run.js --frontier` verifies all boxed widths, prices and disjoint clipping counts.
- `node run.js --r4` independently replays the full finite aspect-four claim.
- `node run.js --aspect R` reproduces a specified nonempty exact residual aspect, and its actual original audit; see expected.json.
- `node run.js --ideal` replays all three exact common-model rational segments, with literal controls.
- `node run.js --full` checks all stages and all exact residual aspects. The full ideal and exact replays can take substantial time. Per-stage results are printed on completion.
