# Integer certificates by Kronecker substitution

Let \(p\in\mathbb Z[x_0,\ldots,x_{s-1}]\) have degree at most \(d\)
in each variable and coefficients of absolute value strictly less than
a positive integer \(b\). Then \(p=0\) if its exact value at
\[
x_i=b^{(d+1)^i}\qquad(0\le i<s)
\]
is zero.
[Lean verification](KroneckerCertificate.lean)

For an integer polynomial \(P(X)\), write \(P(X)=c+XQ(X)\), where
\(Q=P.\mathrm{divX}\). If \(P(b)=0\), then \(b\mid c\). The strict
bound \(|c|<b\) gives \(c=0\), so \(Q(b)=0\). The coefficients of
\(Q\) still satisfy the same bound. Induction on the degree gives
`polynomial_eq_zero_of_eval_zero`, with the constant case handled by
evaluation. The argument permits signed coefficients.

The substitution \(x_i\mapsto X^{(d+1)^i}\) sends the monomial of
exponent vector \(m\) to the power of \(X\) with exponent
\[
e(m)=\sum_{i=0}^{s-1}m_i(d+1)^i.
\]
This encoding is injective on vectors with \(m_i\le d\). Reducing
an equality of encoded exponents modulo \(d+1\) identifies the first
digit. Canceling this digit and the common factor \(d+1\) leaves the
same test for the remaining digits. Thus the substitution preserves
each nonzero coefficient and introduces only zero coefficients at
unused exponents. Apply the univariate test to the substituted
polynomial at \(X=b\).

Use `eq_zero_of_kronecker_eval_zero` for `Fin s` variables, or
`eq_zero_of_ordered_kronecker_eval_zero` with an explicit order on any
finite variable type. `eq_of_kronecker_eval_eq` checks equality of two
polynomials using a bound on their coefficient differences. For
example, a common coefficient bound \(R\) on both sides allows any
integer \(b>2R\).

The example `four_cycle_quadratic_certificate` uses the actual
`2413` gap slice \(g(t)=e+tT_{2413}\). It bounds the coefficients of
\(K(g(X))-2(1+X)\) strictly below eleven in absolute value and checks
the integer value
\(K(g(11))=24\). The univariate certificate gives the full polynomial
identity. The coefficient bounds come from the terms of the polarized
quadratic, and the evaluation uses the integer matching coordinates.
[The four-cycle slice](MatchingDetCertificate.md)

For a matching eliminant certificate, the cleared determinant identity
checks the sampled value of \(\mathcal E\) whenever the sampled value
of \(K\) is nonzero. If the degree and coefficient bounds also cover
the nonzero polynomial \(K\), the same single-point theorem ensures
that its sampled value is nonzero.
[Cleared determinant identity](SpectralTangent.lean)
