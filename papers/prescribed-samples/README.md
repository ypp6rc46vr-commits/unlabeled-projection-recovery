# Completing prescribed samples for four unlabeled polynomials

Jiming Zhang · English preprint v02 · [PDF](en/main.pdf) · [LaTeX](en/main.tex) · [Checksums](SHA256SUMS)

At each sampling point we see four values, including multiplicities, without knowing which polynomial produced each value. The paper determines how many points can be prescribed before the remaining locations are chosen. It also treats losses, errors in readings, and replacement of sample locations as different problems.

For degree bound $D \ge 2$ and $3D+1 \le m \le 4D$, there exists a design tolerating any $r$ replacements exactly when $r \le m-2D-3$. The final nodes are distinct and known, and true values are measured at the new locations. This is an existence statement about the original design, not a guarantee for every table.

## Verification scope

[Lean sources](lean/) · [ZIP](lean-source.zip) · [Clean compilation record](clean.log) · [Types and axioms](local.log)

The archive includes the 268 local modules used in the clean reconstruction. The [audit](lean/Audit.lean) lists 12 declarations, including three beyond the nine corresponding checks in the earlier archive cited in the paper. They cover independent completions, the critical criterion for prescribed nodes avoiding infinity, dimension statements in terms of projections and algebraic independence, and the existence threshold for replacements. The planar case, chart transitions, semialgebraic arguments, Hamming distance, integer construction and bit bounds use paper proofs. The short integer existence bound is not a polynomial-time search or decoding guarantee.

In Lemma 7 retain the preceding hypothesis that an independent completion fails. The rank inequality alone does not supply that hypothesis.

Compile the English source three times with pdfLaTeX. To reproduce the formal checks, run the following with elan installed:

```sh
shasum -a 256 -c SHA256SUMS
cd lean
shasum -a 256 -c SHA256SUMS
lake exe cache get
lake build Check119
lake env lean Audit.lean
```

Generative AI tools were used in developing theorem proofs, writing Lean code, and drafting the manuscript. Internal checks are not external peer review. The [MIT license](lean/LICENSE) applies only to the original Lean code, not to the paper or dependencies.
