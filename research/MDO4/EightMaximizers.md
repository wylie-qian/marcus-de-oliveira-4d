# Eight maximizing permutations imply signed unitary support

Let \(U\) be an arbitrary complex unitary of size four, let \(A\) have complex rank at most two, and let \(M\) bound the real parts of the 24 permutation products of \(A\). If at least eight attain \(M\), then

\[
 \sum_{\sigma\in S_4}w_\sigma(U)\,\Re\!\prod_i A_{i,\sigma(i)}\ \le M .
\]

The theorem includes equalities among the ordinary coefficients. The contact-growth theorem preserves the chosen unitary and original row order, so the surviving finite support test concerns seven maximizing permutations. [Eight-contact theorem and original declarations](EightMaximizers.lean) · [Contact growth](CurveContactGrowth.lean)

Eight contacts leave at most five positive ordinary coordinates after normalization at an exceptional ray. Of the 81 canonical five-axis supports, the earlier five-cycle theorem covers eight. On the 73 remaining rows the matching eliminant equals \(-432q^2\) as an integral polynomial. The integer determinant at a Kronecker point, the coefficient bound and the coordinatewise sextic degree certify this identity even where the quadratic height denominator vanishes. [Coverage](FiveBudgetTable.lean) · [All 73 integer determinants](FiveKroneckerValue.lean) · [Full polynomial identities](FiveSectionCertificate.lean)

Every one of these 73 factors is strictly positive whenever the genuine unitary cost is below the claimed lower bound. The disjoint groups contain 18 direct coefficient checks, 10 principal slacks, 12 deletions, three projected budgets, four factored deletions, fourteen combinations on smaller faces, one three-principal case, seven ordinary chambers, three ordered chambers and one fractional chamber. Strict positivity contradicts the vanishing eliminant required by a genuine rank-two matrix. [Complete signs](FiveCompleteSigns.lean) · [Unitary budget implication](SectionBudget.lean)

The original H2 and its four-dimensional parent are each equivalent to the same predicate on six-axis representatives. Of the 106 six-axis supports, the five-cycle theorem already removed three. A fourth, \(\{0,7,8,9,11,12\}\), is excluded by its matching lift equations and a separately certified polynomial square. The resulting list contains 102 assertions. The other eight Hessian exceptions and the regular positive-factor cases belong to this remaining layer. [Six-axis coverage](SixBudgetTable.lean) · [Mixed support](MixedCycleThird.md) · [Conditional use of H1](Closure.lean)
