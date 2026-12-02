# Physical symmetries of the canonical budget

For a stabilizer label \(r\), let \(q\) be its permutation of the four
labels. Apply the same row and column relabeling to the unitary \(U\)
and the score matrix \(A\). For odd \(q\), also transpose both matrices.
This preserves unitarity and the score matrix rank. The resulting
matching product and signed weight at \(\sigma\) equal the old ones at
\(q\sigma q^{-1}\) for even \(q\) and \(q\sigma^{-1}q^{-1}\) for odd
\(q\). For the transpose, reindex the product by \(\sigma\). The
determinant is unchanged by transposition, and \(\sigma\) and its
inverse have the same sign.
[Physical action](BudgetSymmetry.lean) · [Joint relabeling](BlockGapRelabel.lean)

The verified vertex permutation \(v_r\) records the matching action.
It fixes \(e_+\) as a function and satisfies
\(T_{a_r(i)}(v_r(p))=T_i(p)\), with \(a_r\) the axis permutation.
Consequently the transformed expectation of \(e_+\) is unchanged and
the transformed cost of axis \(i\) is the old cost of \(a_r(i)\).
A normalized gap with coefficient vector \(x\) has transformed vector
\(x\circ a_r\). Its positive support is the inverse image of the old
support, and its total cost is unchanged.
[Finite action](ContactOrbitData.lean) · [Canonical coordinates](BlockGapCoordinates.lean)

The proposition `BudgetOn S` tests gaps with positive support
exactly \(S\). The theorem `budgetOn_map_iff` identifies the tests
for \(S\) and its image under any of the 24 symmetries.
The inverse uses \(q^{-1}\) with the same transpose flag.
The theorem `canonical_budget_support_of_representatives` combines
proofs on a collection of representatives meeting every support of
size at most six into the canonical budget proposition equivalent to
H2.
[Orbit transfer](BudgetSymmetry.lean) · [Seven-contact target](SevenContactTarget.lean)
