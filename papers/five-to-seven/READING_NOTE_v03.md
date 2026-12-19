# Unlabeled projections of five, six and seven points

Jiming Zhang · Reading note for the English edition, v03

## What the seven-point interval means

In Theorem 1 (p. 1), the seven-point entry for $17\le d\le31$ gives the uniform bounds

$$
3d\le m_d(7)\le\widetilde m_d(7)\le3d+3.
$$

Every real table with fewer than $3d$ rows fails. At the upper endpoint, every table whose entries are jointly algebraically independent over the rationals separates all seven-point multisets. The table is fixed before the inputs are chosen. The example of the “next row count” in the introduction concerns $d=32$, where the three exact thresholds are $94,95,96$.

The gap mentioned on p. 22 describes the interval reported in the table and the uniform real-valued comparison used in the proof. Individual dimensions may admit sharper comparisons. The cutoffs in the table are sufficient, with no claim of optimality.

**The rank-six calculation (pp. 18–19).** Consider only the case without an axis in which the maximum transposition distance between the selected rank-two matchings is three. Write $m=3d+\delta$, $D=d-1$, and let $k$ count these rows with multiplicity. The rank count and Lemma 15 give

$$
3d+3\delta-9\le k\le 14D/5.
$$

The two real bounds contradict each other exactly when $d+15\delta>31$. At $m=3d$ this comparison requires $d>31$. The proof in Section 7 uses $\delta=3$ throughout $17\le d\le31$.

To see why the comparison need not be sharp in each dimension, consider the same branch at $\delta=0$. The two parity classes have separate integer counts. Distances within each are even and at most three, hence at most two. Applying Lemma 15 to each class before adding gives $k\le2\lfloor7(d-1)/5\rfloor$.

| Dimension | Lower bound on $k$ | Sum of the two integer upper bounds |
|---:|---:|---:|
| 28 | 75 | 74 |
| 30 | 81 | 80 |

These comparisons exclude this particular branch at $3d$ rows in those two dimensions. They leave the other cases to be checked separately. The thresholds stated in Theorem 1 are unchanged.

## Conventions in the proofs

- **Ranks and selected matchings (pp. 4–5, 10–11, 19–20).** Cancel common points with their shared multiplicities. Then $r$ is the affine dimension of the union of the remaining inputs. Choose one matching $g$ per row. The rank assigned to the row is the dimension of the span of the differences $x_j-y_{g(j)}$. In Lemma 8 the parity condition concerns the seven selected matchings. The plane count at the end of the rank-six argument likewise ranges over the selected rank-two planes. Lemma 4 uses coordinates of a real basis in the fixed rational coordinate system, with the same field for the quotient coordinates.
- **Blocks and axes (pp. 6, 12–13).** The two-value condition giving an alternating cube applies within a block modulo the span of three independent axes. In Lemma 11, after common dual points are canceled, the residual configuration is nonempty. Each dual axis lies in the direction space of its affine hull. If three axes are independent, the eight-label minimum per block and fewer than sixteen residual labels leave a single block. Its direction space is then contained in the span of those three axes.
- **Triples (p. 7).** An empty parity class is included in the first case of Lemma 5 by taking $a=0$. In the remaining case every color has strictly less than half its class. An odd class must therefore contain all three colors, so one row of each color can be reserved.
- **Lemmas 9 and 10 (p. 12).** Lemma 9 concerns the five-point, $d=5$, rank-four case without axes, with thirteen rows, at least twelve rank-two rows and a pair of rank-two matchings at distance at least three. In Lemma 10 the bound $P=n-2$ and the rank bound for matchings missing the axis use $r=n$. The derangement is relative to the matching defining the axis.
- **Seven-point notation (pp. 16–19).** A unitrade is a support meeting each coordinate line in zero or two points. Lemma 13 starts with signed integer multiplicities and derives the structure before making the comparison with Potapov. In the rank-five argument $b$ counts external rank-two rows. In the rank-six use of (5), $b=s-p=4$ is a dimension.

The results concern injectivity. They provide no efficient reconstruction algorithm or quantitative noise guarantee. The verification statement on p. 22 refers to the specified archived declarations under their hypotheses. The calculation with the separate integer bounds above is a reading aid for the paper proof.
