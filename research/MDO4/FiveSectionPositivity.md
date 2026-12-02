# Direct positivity on five axes

Lean checks eighteen of the seventy-three five-axis tables by their
coefficients. These have a positive constant and nonnegative remaining
coefficients. The theorem `mem_coefficientCases_iff` checks this test
against every row of the table.

Ten further rows pass the degree-two principal-slack test. Their row numbers
are \(5,6,8,11,13,15,17,21,22,24\). The distinguished coordinate is the
second principal coordinate in rows \(8,15,17,22\), and the first principal
coordinate in the other six. The exact checks establish that the slack
expansion has no negative coefficients and contains a positive multiple
of \(u^2\), where \(u\) is the slack supplied by the genuine unitary cost.
[Principal-slack proof](PrincipalSectionPositivity.md)

`covered_card` records the total of twenty-eight distinct rows.
`evaluate_pos` proves their strict positivity on the original strict
unitary budget, including its nonnegative-coordinate boundaries.
[Lean proof](FiveSectionPositivity.lean) · [Signed tables](FiveSectionData.lean)
