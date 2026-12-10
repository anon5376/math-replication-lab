# E50 completeness and independent certificates

The proof concerns every multiplicity and the full closed conductor range $c/m\le4.82$. This table refers to the proof's actual accepted-family and real-parent hypotheses, not just to file execution. All files below are exact standard-library Python. [Changed analytic estimates](extension-proof.md) specify how to apply them. The unchanged analytic constructions are collected in the [base E11 proof](../conductor-ratio-482-e11/README.md).

| Verifier | Exact role |
|---|---|
| [01](certificates/01-common-accepted-deletion-entropy.py) | Unchanged coupled-deletion entropy and same-marginal truncated-moment test, with the common legal padded deletion and relative harmonic allowance .00060. |
| [02](certificates/02-wide-coarse-density.py) | Unchanged wide positive-law coarse exclusion above .879. The new lower splice and upper weak scalar separately check its t bound. |
| [03](certificates/03-lower-coarse-phase.py), [04](certificates/04-lower-fine-phase.py) | Unchanged lower quartic exclusion with $t\le1.05020$ and true $\rho>.835$, under larger Fourier tolerance .00057. |
| [05](certificates/05-cubic-same-grid-pt.py) | Unchanged cubic P/T root caps. The new actual cubic pre-seed omissions are checked in 07 and 08. |
| [06](certificates/06-e50-rank-inputs.py) | E50 real rank reload, Q-only comparison, separate omitted grid and height errors, and signed physical first sine input. Applies the [pinned all-conductor small-multiplicity theorem](https://github.com/anon5376/math-replication-lab/blob/4d0d686f8750f7976e07ab513093a7f746a3b653/math/wilf/STRONGER_CUBIC_BOUND.md). |
| [07](certificates/07-e50-cubic-upper.py), [08](certificates/08-e50-depth-inputs.py), [09](certificates/09-e50-linked-depth-colors.py) | Real cubic seed upper regular/clipped and depth-four color joins with the actual E50 omissions. |
| [10](certificates/10-e50-lower-quartic-height.py) | Actual lower quartic height through 4.75; same-r endpoint splice to 03–04. |
| [11](certificates/11-upper-weak-scalar.py) | Old weak real ν>4.06 forward shelf; upper-strip baseline density and $t<1.062$. |
| [12](certificates/12-nonshelf-absolute-budget.py) | Independent non-shelf absolute $\nu>4.69$ on three real Q subbands. |
| [13](certificates/13-upper-true-shelf-scalar.py), [14](certificates/14-upper-real-first-and-high-phases.py) | Real strong-budget forward shelf establishes the true support $z<.612573,t<1.061$; independent physical first orientation and verified exclusion of the two high third sectors. |
| [15](certificates/15-early-height-and-left-gates.py), [16](certificates/16-true-fine-angular-support.py), [17](certificates/17-early-coarse-and-fine-105040.py) | Actual early conditional t gate, fine legal angular support, and all-phase exclusion of $\rho\ge.85$ at $t\le1.05040$. The sign-free early z cuts are part of 15. |
| [18](certificates/18-literal-ineligible-extension-credit.py) | Actual negative-low [.43,.46]; score credit only for true below-conductor extensions. The proof uses that the low-view binomial prior is the genuinely independent uniform label prior; no synthetic accepted law. |
| [19](certificates/19-positive-upper-affine.py), [20](certificates/20-positive-after-sign-free-left.py), [21](certificates/21-positive-intermediate-density.py) | Positive-low above .36, the two surviving left remainders, and all density branches on the seam [.31,.36]. |
| [22](certificates/22-negative-middle-density.py), [23](certificates/23-negative-late-bridges.py), [24](certificates/24-negative-early-contours.py), [25](certificates/25-negative-tail-and-positive-start.py) | Negative-low density-responsive middle, unconditional late bridges, actual early pieces, and unconditional tail plus positive start. |
| [26](certificates/26-closed-cover.py) | Exact union of closed z intervals on both Q halves and both low signs. |

## Complete upper coverage

The real support is $z\in[.25,.612573)$, and the following checked upper endpoints are deliberately farther out than that actual support.

- Positive low for $Q\le4.8$: sign-free exclusion up to .303, then [.303,.32] by 20. Positive low for $Q\ge4.8$: sign-free exclusion up to .294, then [.294,.32] by 20. Shared overlap [.31,.36] by 21, then [.36,.385], [.38,.42], [.40,.44], [.44,.48], [.46,.52], [.52,.56], [.54,.6140] by 19. The old unsplit positive test near the left boundary is not used.
- Negative low for $Q\le4.8$: sign-free exclusion up to .303, split [.303,.3135] and [.3135,.324], then [.324,.342] and [.342,.36] by 24; [.36,.385] and [.375,.40] by 22.
- Negative low for $Q\ge4.8$: sign-free exclusion up to .294, split [.294,.3045] and [.3045,.315], then [.315,.332] and [.332,.35] by 24; [.35,.385] by 22 and [.385,.42] by 23.
- Shared negative tail: [.40,.44] by 23; [.43,.46] by 18; [.45,.48], [.47,.51], [.50,.57], [.54,.6140] by 25. No early .85 hypothesis is used on these tail charts.
- The first and both high third orientations are handled by 14 before either low cover. The line $Q=4.8$ and the internal density endpoints belong to both adjacent closed rectangles.

No step is justified by sampling, widening an unchanged E11 numerical premise without proof, or borrowing a cap from the wrong density interval. All covered branches do use the common canonical words, genuine prefix law, and literal parent marks of the base proof.
