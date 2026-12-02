# Eleven maximizing permutations and the remaining tests

For every four-dimensional unitary \(U\), every complex matrix \(A\)
of rank at most two, and every maximum \(M\) of the real matching
products, eleven or more maximizers imply

\[
 \sum_\sigma w_\sigma\,\Re\prod_i A_{i,\sigma(i)}\le M .
\]

Indeed, a strict failure gives a canonical negative exceptional
direction while preserving the number of maximizers. Within that
canonical gap, the number of maximizers plus the number of positive
ordinary axes equals thirteen. Hence eleven maximizers leave at most
two positive axes. The 24 symmetries transport the actual unitary and
rank-two score together. [Contact count and transfer](ContactCountBudget.lean) · [Canonical decomposition](BlockGapCoordinates.lean) · [Orbit cover](ContactOrbitCover.lean)

There are nine two-axis representatives. Five are contained, after
relabeling, in the five-crossed-block and two-singleton slice already
excluded by the matching quadrics. The other four have a principal
block. Two distinct principals give \(xy<1\) under a strict unitary
budget, whereas the Hessian at the forced height is nonsingular there.
For the three mixed pairs the Hessian is nonsingular at every allowed
height on the whole nonnegative quadrant. The same exclusions allow
zero coefficients. [Five-crossed-block budget](BudgetFiveCycles.lean) · [Two principals](BudgetPrincipalPair.md) · [Two mixed pairs](BudgetPrincipalMixed.md) · [Remaining crossed pair](BudgetPrincipalCross.md)

After the two-axis theorem and all subsets of the five-crossed-block
slice, the budget representatives left in the Lean target are:

| Positive axes | 3 | 4 | 5 | 6 |
| --- | ---: | ---: | ---: | ---: |
| All representatives | 25 | 51 | 81 | 106 |
| Remaining representatives | 16 | 40 | 73 | 103 |

The original H2 and its four-dimensional parent are both equivalent
in Lean to `FiniteBudgetTarget.RemainingBudget`. This asks for the
budget on those 232 representatives. Exact polynomial certificates and
the real matching arguments cover them in the written classification.
Their kernel replay is the outstanding part of the two original
declarations. [Equivalences and eleven-contact theorem](FiniteBudgetTarget.lean) · [Classification](ContactBudgets.md) · [Exact polynomial sections](EliminantSections.md)
