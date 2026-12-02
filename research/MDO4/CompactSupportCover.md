# Lower supports from closed six-axis sections

The 81 canonical five-axis supports are covered by 18 ordinary six-axis
sections and the physical stabilizer images of the five-cycle exclusion.
Every support of size at most five extends to a five-axis support.
The same containment witness applies to the smaller support.

`CompactSupportCover.lean` checks the witnesses against the Lean
stabilizer and section axes. `lower_budget_of_selected` takes
`ClosedRows`, which certifies each subset of each selected section.
`closed_rows_of_certificates` obtains this interface from the section
squares and strict positivity on the full nonnegative orthant. A full
six-axis budget with a positivity proof on the open orthant can use the
lower-support theorem on its proper faces, which have size at most five.

`CompactSupportCoverCertified.lower_budget` supplies the closed rows
from `SixSignCases` and `SixKroneckerValue`. The two original positive
implications, `remaining_H2_of_rows` and `four_of_rows`, take exactly
the 103 residual six-axis budgets. The five-cycle theorem supplies the
other three six-axis representatives. These implications bypass the
separate four- and five-axis determinant certification layers.

The six-axis sign proofs still use lower-dimensional polynomial
inequalities. For example, the sign for row 43 uses four-axis row 10
and five-axis row 23 as positive face divisors. A deployment that
extracts only the positive proof should retain the corresponding
sign declarations and their polynomial data.

The standard-library checker reconstructs every witness from the
24 Lean permutations and the six-axis section table.

```sh
python -E -s -B -OO CompactSupportCover.py
```
