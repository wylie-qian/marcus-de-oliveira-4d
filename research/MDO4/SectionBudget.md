# From an integer section identity to a unitary budget

Fix a complex matrix \(A\) of rank at most two, a height \(M\), and
a positive normalization \(\mu\). Suppose its gap in the fourteen
matching coordinates equals \(\mu g\). Multiply the first row of
\(A\) by \(\mu^{-1}\) to obtain \(B\). Each permutation product
contains exactly one entry from that row, so the products of \(B\)
are the products of \(A\) divided by \(\mu\). Left multiplication
by the diagonal scaling preserves the rank bound. With height
\(M/\mu\), the matching gap of \(B\) is \(g\). The unconditional
eliminant identity therefore gives \(\mathcal E(g)=0\), including
when \(K(g)=0\).
[Rank-two normalization](SectionBudget.lean) · [Unconditional vanishing](SpectralEliminantContinuity.lean)

Let the chosen ordinary axes be indexed by an embedding
\(a:\{0,\ldots,s-1\}\hookrightarrow\{0,\ldots,12\}\). The integer
polynomial section `sectionGap a` represents
\(e+\sum_j X_j T_{a(j)}\) in the matching coordinates. On a support
contained in these axes, all ordinary coefficients outside the image
are zero. The same reindexing therefore applies to the gap and to
its true unitary cost. At the real assignment \(y_j=x_{a(j)}\), the
evaluated section is the normalized gap above.

The theorem `budgetOn_of_section_square` uses an exact integer
identity \(\mathcal E(\texttt{sectionGap}\ a)=-432q^2\). Evaluation
commutes with \(\mathcal E\) and gives \(q(y)=0\) on every realized
rank-two gap in the section. Strict positivity of \(q(y)\) whenever
the true cost is below \(-\mathbb E_Ue\) thus gives `BudgetOn` for
any support contained in the axes. It suffices that the coefficients
of \(q\) be nonnegative and its constant be positive, since all
\(y_j\) are nonnegative. This case is `budgetOn_of_nonneg_section_square`.
[Section coefficient setup](SpectralCoefficientBound.lean) · [Budget and symmetry](BudgetSymmetry.lean)
