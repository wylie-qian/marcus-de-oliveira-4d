# The sixteen remaining three-axis budgets

The sparse integer polynomial table \(q_j\) for each residual
three-axis representative uses the normalization \(q_j(0)=1\).
For nine tables, Lean checks the positive constant and nonnegative
remaining coefficients directly. For the seven mixed tables, Lean
matches the ordered axes and proves \(4q_j=Q_j\) by expanding the
corresponding factorization. Their strict positivity follows from
the ordinary-cost bounds for the genuine unitary.
[Integer tables](TripleSectionData.lean) · [Mixed budget bounds](ThreeAxisPositivity.lean)

The theorem `evaluate_pos` supplies positivity for all sixteen
tables on the actual strict budget. `SectionSquares` is the common
hypothesis that each integer section satisfies
\[
\mathcal E\bigl(e+\textstyle\sum_i X_iT_{a_j(i)}\bigr)=-432q_j^2.
\]
With this hypothesis, the section budget theorem proves all sixteen
budgets. The kernel checks that the table supports are exactly the
residual representatives of size three. The previous two-axis result
and the five-cycle subsets cover the other supports of size at most
three. Transport by the physical stabilizer gives every such support,
so `support_of_ten_maximizers` follows from the contact count.
[Section to budget](SectionBudget.lean) · [Finite orbit cover](ContactOrbitCover.lean)

Under the same sixteen square identities, both the original H2 and
the four-dimensional parent are equivalent to the actual unitary
budget on `remainingRepresentatives`. This set is the disjoint union
of the residual lists of size four, five, and six, with respectively
\(40\), \(73\), and \(103\) supports. Lean checks the total of \(216\).
`TenMaximizers` supplies the certified section squares to obtain the
unconditional support theorem and both finite equivalences.
[Reduction and count](ThreeAxisBudget.lean) · [Certified squares](TripleSectionCertificate.lean) · [Unconditional results](TenMaximizers.lean)
