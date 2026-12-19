# Unlabeled projections of five, six and seven points

Jiming Zhang · English preprint v03 · [PDF](en/main.pdf) · [LaTeX](en/main.tex) · [Reading note](READING_NOTE_v03.md) · [Checksums](SHA256SUMS)

The paper gives proofs of [previously tabulated bounds](../../README.md#verified-thresholds). The measurement table is fixed before the point multiset is chosen. Points may repeat, and each row returns an unordered list.

| Points | Dimension | Number of rows |
| --- | --- | --- |
| 5 | 2 | 5 |
| 5 | at least 3 | 3d − 2 |
| 6 | at least 10 | 3d − 1 |
| 7 | 17 through 31 | between 3d and 3d + 3 |
| 7 | at least 32 | 3d |

The table applies to the least number of rows for which some real table works and to the least number for which almost every real table works. The interval for seven points reports uniform bounds, not a claim that the two endpoints cannot be improved at individual dimensions. The paper concerns injectivity, not an efficient recovery algorithm or robustness to noise.

## Verification

The corresponding Lean statements are in the [existing source tree](../../lean/) and [source archive](../../lean-source.zip). The paper cites [this snapshot](https://github.com/ypp6rc46vr-commits/unlabeled-projection-recovery/tree/5ef3d5478a32d75bbba4c318e26043ed7356ad1e). The [paper-specific audit](Audit.lean) lists all 13 declarations cited in the verification section, including five not printed in the original repository audit. See the [types and axiom dependencies](audit.log). The formal proofs and the written account take different routes in some cases; the audit does not verify every intermediate argument in the paper.

Compile the standalone source three times with pdfLaTeX in `en/`. From this paper directory with elan installed:

```sh
shasum -a 256 -c SHA256SUMS
cd ../../lean
shasum -a 256 -c SHA256SUMS
lake exe cache get
lake build Check119
lake env lean ../papers/five-to-seven/Audit.lean
```

The [MIT license](../../lean/LICENSE) covers original Lean code only. Generative AI tools contributed to proof development, Lean code and drafting. Internal checks do not constitute peer review.
