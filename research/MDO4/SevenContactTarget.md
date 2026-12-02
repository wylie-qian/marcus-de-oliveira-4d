# The canonical seven-contact target

For a complex matrix \(A\) of rank at most two, write
\(g_p=M-\Re\prod_i A_{i,p(i)}\). Suppose a genuine four-dimensional
unitary has \(\mathbb E_Ue_+<0\) and
\[
 g=\mu\left(e_++\sum_i x_iT_i\right),\qquad
 \mu>0,\quad x_i\ge0,\quad \#\{i:x_i>0\}\le6 .
\]
The proposition `CanonicalBudgetSupport` asks for
\[
 -\mathbb E_Ue_+\le\sum_i x_i\,\mathbb E_UT_i.
\]
These are the ordinary coefficients and actual unitary block masses
used by the finite support tests.
[Lean target](SevenContactTarget.lean) · [Finite support tests](ContactBudgets.md)

For the forward reduction from a support failure, fix the unitary,
the retained order \(0,1,2\), and a maximizing matching \(p\).
The real excess is the signed mean minus the height at \(p\).
The single-step curve theorem grows the contact set while keeping all
heights at most the reference height and the excess positive. Iteration
produces at least seven contacts with \(U,p\) still fixed. The original
chart gives an actual rank-at-most-two score matrix. Joint relabeling
chooses the canonical exceptional ray and preserves the contact count
and weighted gap. The canonical coordinates then give the displayed
form with at most six positive coefficients and the strict reverse
of the budget inequality.
[Chart realization and iteration](ContactGrowth.lean) · [Curve growth](CurveContactGrowth.lean) · [Canonical budget](BlockGapRelabel.lean)

Support on the fixed lifted order on \(\operatorname{Fin}(4)\) implies
H2 by choosing the omitted and retained indices from an index
equivalence before choosing the nodes and functional. Conversely,
H2 implies support for every rank-at-most-two score matrix. Hence
the expectation of \(g\) is nonnegative, which gives the budget
inequality after division by \(\mu\).
[Fixed rows and rank-two support](RankTwoSupport.lean)

The Lean theorems `remaining_H2_iff_canonical_budget_support` and
`four_iff_canonical_budget_support` give both equivalences. The
versions ending in `_of_growth` take the single-step statement as
an explicit hypothesis.
