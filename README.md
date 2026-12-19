# Unlabeled projection recovery

A sensor reports a list of scalar projections, but not which point produced each reading. How many directions must be chosen **before** seeing the points to determine every input, including repeated points? A different matching is allowed on each row; the recovered point multiset must agree up to one global permutation.

## Manuscripts

- **Sharp uniform projection thresholds for triples and quadruples** · [English PDF](papers/small/en/main.pdf) · [LaTeX](papers/small/en/main.tex) · [中文译稿](papers/small/zh/main.pdf) · [中文源码](papers/small/zh/main.tex)
- **How many unlabeled projections suffice in high dimension?** · [English PDF](papers/recovery/en/main.pdf) · [LaTeX](papers/recovery/en/main.tex) · [中文译稿](papers/recovery/zh/main.pdf) · [中文源码](papers/recovery/zh/main.tex)
- **Unlabeled projections of five, six and seven points** · [English PDF](papers/five-to-seven/en/main.pdf) · [LaTeX](papers/five-to-seven/en/main.tex) · [Reading note](papers/five-to-seven/READING_NOTE_v03.md) · [Proof scope and 13 declarations](papers/five-to-seven/)
- **The integer leading coefficient for recovery from unlabeled projections** · [English PDF](papers/integer-coefficient/en/main.pdf) · [LaTeX](papers/integer-coefficient/en/main.tex) · [Proof scope and separate Lean package](papers/integer-coefficient/README.md)
- **Completing prescribed samples for four unlabeled polynomials** · [English PDF](papers/prescribed-samples/en/main.pdf) · [LaTeX](papers/prescribed-samples/en/main.tex) · [Proof scope and separate Lean package](papers/prescribed-samples/)

These are research preprints, not peer-reviewed publications. See the [proof index and limitations](LEAN.md). Compile each standalone source three times in its own directory with pdfLaTeX (English) or XeLaTeX (Chinese).

## Leading term for every fixed point count

Put q = ⌊log₂(2n)⌋. Every real measurement table that recovers all multisets of n points needs at least q(d − 1) + 1 rows. Almost every table with qd + (n − 1)² rows suffices. For fixed n, both the optimal and the typical thresholds divided by d therefore tend to q. For example, nine points require at least 4d − 3 rows, and 4d + 64 suffice generically.

The [new preprint](papers/integer-coefficient/en/main.pdf) determines the coefficient left as an optimization problem in the high-dimensional paper. Its projection results are paper proofs, not part of the original Lean audit below.

## Verified thresholds

The bounds below apply both to the minimum for which some real table works and to the minimum for which almost every real table works (Lebesgue measure). The same table must work for all inputs.

| Points | Ambient dimension | Directions | Lean entry |
| --- | --- | --- | --- |
| 3 | d ≥ 2 | 2d | `Three52.exact_three` |
| 4 | d ≥ 2 | 3d − 2 | `Q122.threshold` |
| 5 | d = 2 | 5 | `F51Plane.threshold` |
| 5 | d ≥ 3 | 3d − 2 | `Tri51.threshold` |
| 6 | d ≥ 10 | 3d − 1 | `Hex52.threshold` |
| 7 | 17 ≤ d ≤ 31 | [3d, 3d + 3] | `Rainbow53.interval` |
| 7 | d ≥ 32 | 3d | `Seven53.exact_rows` |

For instance, in dimension 10, going from four points to five costs no extra directions (28), whereas six points require 29. This is an identifiability result, not an efficient decoder or a noise guarantee.

- `Flag50.sharp` treats powers of two in sufficiently high dimension. `Slope50.slope` gives a rational leading coefficient for the **typical** threshold at fixed cardinality.
- `M122Pre.four_multiset` treats moment-curve directions. `Cyclic122.almost_all` and `Cyclic122.sharp` address completion after some nodes are fixed.
- `Direct52.maximum` concerns only the specified direct-sum class. A bound for that class is not a threshold for general point sets.

The archive includes proofs of supporting and previously known results as well as the main claims. It is not a claim of priority for every entry.

## Formal proof archive

Jiming Zhang · Lean 4.24.0 · [Source archive](lean-source.zip) · [Checked theorem signatures](audit.log)

The [browsable source tree](lean/) and the ZIP contain a pinned mathlib revision, the local source modules and their checksums. With Lean installed via elan, run from a clean checkout:

```sh
cd lean
shasum -a 256 -c SHA256SUMS
lake exe cache get
lake build Check119
lake env lean Audit.lean
```

The audit lists the exact hypotheses and axiom dependencies of 24 selected declarations. This does not certify additional claims outside those statements.

Archive SHA-256: `390713563dee9027961665863a3cc55f67d2da2947032ca42c6f24d0786d4267`

The original Lean code is MIT-licensed (see `lean/LICENSE`). This does not license papers or third-party dependencies. AI tools assisted with proofs, Lean code and writing.
