# Interpolation on the natural simplex

Let \(p\) be a multivariate polynomial of total degree at most \(d\)
over \(\mathbb Q\). If it vanishes at every natural vector \(k\) with
\(\sum_i k_i\le d\), then \(p=0\). The Lean statement works over any
characteristic-zero integral domain.

If \(p\ne0\), choose a supported monomial of maximal total degree,
with exponent vector \(m\). For variable \(i\), take the \(m_i+1\)
distinct points \(0,\ldots,m_i\). Alon's combinatorial Nullstellensatz
gives a point of this product grid where \(p\) is nonzero. Every point
of that grid has coordinate sum at most \(\sum_i m_i=\deg p\le d\).
This contradicts the supplied evaluations.
[Lean proof](SimplexInterpolation.lean)

`eq_of_eval_eq_simplex` applies the result to the difference of two
polynomials. `eq_of_eval_eq_fin_simplex` expresses the same test using
coordinates in `Fin (d+1)`, which is convenient for a finite exact
determinant certificate.
