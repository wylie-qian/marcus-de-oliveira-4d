# Five-axis positivity by deleting one axis

For an upper table \(F\), remove one coordinate \(s\) and reorder the
remaining coordinates to obtain \(y\). With the lower table denoted by
\(G\), the certificate checks the coefficients of

\[
R=a F-\left(a+\sum_k b_k s^k\right)G(y).
\]

Here \(a>0\) and \(b_k\ge0\) are integers. When these coefficients are
nonnegative, \(R\ge0\) for nonnegative coordinates. Strict positivity
of \(G(y)\) implies strict positivity of \(F\). The checker combines
equal monomials in the cleared integer table and proves that the
combined table has the same evaluation.
[General exact check](SectionDominance.lean)

On the strict unitary budget for \(F\), dropping the nonnegative cost
of the deleted axis preserves the strict inequality. The certified
stabilizer and coordinate permutation carry the remaining costs to
the budget for \(G\). The lower table is then strictly positive by the
four-axis theorem.
[Lower-table positivity](NineMaximizers.lean)

The twelve upper row numbers are
\(9,16,29,31,39,41,45,46,47,57,65,69\).
All twelve certificates use \(a=1\). The multipliers are \(1\) in rows
\(29,41\) and \((1+s)^2\) in the other ten. Rows \(9,31,41\) use
stabilizer indices \(2,16,2\), respectively. The others retain the
original lower-axis ordering.

Lean verifies the reordered axes and residual coefficient signs.
`disjoint_direct` and `union_card` check that these twelve rows add to
the twenty-eight direct rows, giving forty certified five-axis factors.
[Lean verification](FiveSectionDeletion.lean) · [Direct five-axis certificates](FiveSectionPositivity.md)
