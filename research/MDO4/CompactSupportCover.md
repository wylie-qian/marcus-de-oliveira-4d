# Lower supports from closed six-axis sections

The 81 canonical five-axis supports are covered by 18 ordinary six-axis
sections and the physical stabilizer images of the five-cycle exclusion.
Every support of size at most five extends to a five-axis support.
The same containment witness applies to the smaller support.

`CompactSupportCover.lean` checks the witnesses against the Lean
stabilizer and section axes. `lower_budget_of_selected` takes
`ClosedRows`, which certifies each subset of each selected section.
`closed_rows_of_certificates` obtains this interface from the section
squares and positivity under the strict unitary budget with all
nonnegative coefficient vectors permitted. A full
six-axis budget with a positivity proof on the open orthant can use the
lower-support theorem on its proper faces, which have size at most five.

`CompactSupportCoverCertified.lower_budget` supplies the closed rows
from `SixSignCases` and `SixKroneckerValue`. The two original positive
implications, `remaining_H2_of_rows` and `four_of_rows`, take exactly
the 103 residual six-axis budgets. The five-cycle theorem supplies the
other three six-axis representatives. The H2 wrapper uses contact growth
directly, and the four-dimensional wrapper composes that proof with the
merged H1 theorem. These implications bypass the separate four- and
five-axis determinant certification layers.

The six-axis sign proofs still use lower-dimensional polynomial
inequalities. For example, the sign for row 43 uses four-axis row 10
and five-axis row 23 as positive face divisors. A deployment that
extracts only the positive proof should retain the corresponding
sign declarations and their polynomial data. Traversing proof
declarations identifies the parts needed for a single-file export.
The Lean audit follows types and bodies of the referenced project
declarations. It finds `NineMaximizers.evaluate_pos_table` and its
case partition, as well as the generic five-axis sign dispatchers.
The audit excludes `EightMaximizers`, the four- and five-axis
determinant certificates, and the reverse H2 implications. It checks
the lower-support theorem and the two forward wrappers, whose
full-size six-axis budgets are parameters.

The 103 full six-axis entries and three explicitly listed five-cycle faces exhaust the 106 six-axis representatives. Their masks are distinct, and all have six axes. In the original zero-based axis labels the three faces are `{3,4,7,8,10,11}`, `{3,4,7,8,11,12}`, and `{3,7,8,9,10,12}`. Symmetries 10, 10, and 7 carry them into the five-cycle support. The forward implication uses these witnesses directly. [Coverage and witnesses](SixBudgetTable.lean) · [Application to H2](CompactSupportCoverCertified.lean)

The standard-library checker reconstructs every witness from the
24 Lean permutations and the six-axis section table.

```sh
python -E -s -B -OO CompactSupportCover.py
```

Run `lake env lean` on `CompactSupportCoverAudit.lean` in the fixed
environment after compiling the two cover modules.
