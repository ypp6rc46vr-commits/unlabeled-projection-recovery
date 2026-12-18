# Formal verification index

See [Audit.lean](lean/Audit.lean) for the exact commands and [audit.log](audit.log) for the resulting types and dependencies. The audit checks the declarations below, not the manuscript text, its references or claims of novelty. Some formal proofs follow different arguments from the written proofs.

## The two manuscripts

- **Triples and quadruples.** The two sharp thresholds are in `Three52.exact_three` and `Q122.threshold`. Each describes both the best table and Lebesgue-almost every table. Row matchings need not agree. The lower bounds in this manuscript have prior sources; including proofs does not assert priority.
- **High dimension.** `Slope50.slope` is the rational-slope result for the typical threshold. `Flag50.sharp` and `Flag50.nonpower` handle the power-of-two case and the gap. `Rainbow53.seven` and `Rainbow53.obstruction` handle the seven-point and doubled lower bounds. A finite list of real-algebraic tests is not an implementation or a cost analysis of quantifier elimination.
- **Independent supporting proofs.** The five- and six-point thresholds and the high-dimensional seven-point upper bound are separate formal developments. `Seven53.threshold` needs dimension at least 32. In dimensions 17 through 31 the stated interval is not an equality. The moment-curve and direct-sum results have their own hypotheses and are not assertions about all tables.

## Entry points

| Source | Declarations |
| --- | --- |
| [Three52](lean/Check119/Three52.lean) | `Three52.exact_three` |
| [Q122Threshold](lean/Check119/Q122Threshold.lean) | `Q122.threshold` |
| [Tri51Main](lean/Check119/Tri51Main.lean) | `Tri51.threshold` |
| [F51Plane](lean/Check119/F51Plane.lean) | `F51Plane.threshold` |
| [Hex52Main](lean/Check119/Hex52Main.lean) | `Hex52.threshold` |
| [Hept52Limit](lean/Check119/Hept52Limit.lean) | `Hept52.limits` |
| [Lower53Main](lean/Check119/Lower53Main.lean) | `Rainbow53.seven`, `Rainbow53.interval`, `Rainbow53.obstruction` |
| [Split50Sharp](lean/Check119/Split50Sharp.lean) | `Flag50.sharp`, `Flag50.nonpower` |
| [Slope50](lean/Check119/Slope50.lean) | `Slope50.slope` |
| [M122Pre](lean/Check119/M122Pre.lean) | `M122Pre.four_multiset` |
| [Direct52Main](lean/Check119/Direct52Main.lean) | `Direct52.maximum`, `Direct52.seven` |
| [Cyclic122Main](lean/Check119/Cyclic122Main.lean) | `Cyclic122.almost_all` |
| [Cyclic122Sharp](lean/Check119/Cyclic122Sharp.lean) | `Cyclic122.sharp` |
| [Cyclic122Dimension](lean/Check119/Cyclic122Dimension.lean) | `Cyclic122.dimension_bad`, `Cyclic122.dimension_critical` |
| [Cyclic122Critical](lean/Check119/Cyclic122Critical.lean) | `Cyclic122.critical_iff` |
| [Seven53Main](lean/Check119/Seven53Main.lean) | `Seven53.uniform`, `Seven53.almost_all`, `Seven53.exact_rows`, `Seven53.threshold` |
