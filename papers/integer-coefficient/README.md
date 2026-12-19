# The integer leading coefficient for recovery from unlabeled projections

Jiming Zhang · English preprint, version 2 · [PDF](en/main.pdf) · [LaTeX](en/main.tex) · [Checksums](SHA256SUMS)

The [earlier paper](../recovery/en/main.pdf) characterized the leading coefficient for the typical threshold by a finite optimization problem. Theorem 2 bounds the total weight of balanced subspaces of a signed measure under dimension constraints. Applying this bound to measurement ambiguities gives the integer coefficient in Theorem 1, for both optimal and typical tables. The result is asymptotic for fixed point count; it does not give all finite-dimensional thresholds, a reconstruction algorithm or a noise bound.

## What was checked

The [Lean source](lean/) and [ZIP](lean-source.zip) form a separate project from the [original archive](../../LEAN.md). The [clean build](clean-build.log) and [audit](audit.log) cover 13 declarations, not the full paper.

- [Ranks63](lean/Check119/Ranks63.lean): a fiberwise kernel argument, a recurrence from rank inequalities, and a numerical support bound assuming the initial and pairing inequalities.
- [RankAdd126](lean/Check119/RankAdd126.lean): a binomial estimate, a numerical refinement and a dimension cutoff under explicit hypotheses.

The tensor inequality, derivation of the rank and pairing hypotheses, line reduction, and projection theorems remain paper proofs. The audit prints the exact types and axiom dependencies. AI-assisted internal checks are not external peer review. Generative AI tools were used in developing theorem proofs, writing Lean code, and drafting the manuscript.

## Reproduction

From this directory, verify the files before building. Compile `en/main.tex` three times with pdfLaTeX from inside `en/`. For the formal parts, with elan installed:

```sh
shasum -a 256 -c SHA256SUMS
cd lean
shasum -a 256 -c SHA256SUMS
lake exe cache get
lake build Check119
lake env lean Audit.lean
```

Lean 4.24.0 and the mathlib revision are pinned. The [MIT license](lean/LICENSE) applies to the original Lean code only, not the manuscript or third-party dependencies.
