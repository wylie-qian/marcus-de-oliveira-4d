# The six-axis principal compression

Row 26 has ordinary axes `(0,1,3,6,7,9)`. Write its coordinates as
\((a,b,c,d,e,f)\). The genuine principal block bound gives
\(u=1-ab>0\), and the compressed coordinates
\(y=(a,0,c/u,d/u,e/u,f/u)\) stay strictly within the unitary budget.
The normalized matching polynomial factors into a positive ordinary
polynomial \(P\) and a signed quotient \(R\).

Use \(t=b/u\), so \(b=t/(1+at)\) and \(u=(1+at)^{-1}\).
The numerator obtained after clearing \((1+at)^5\) has five
nonzero powers of \(t\). Equivalently,
\[
R(x)=\sum_{k=0}^{4} b^k u^{5-k} r_k(y).
\]
For each monomial of \(r_k\), the degree in the four rescaled
coordinates is at most \(5-k\). This gives a polynomial identity after
clearing the denominator. It also makes the formula valid directly
when \(a=0\) or \(b=0\).
[Budget and degree-clearing interface](SixChamberProjection.lean)

The constant row \(r_0\) is a positive five-axis divisor. The rows
\(r_1,r_2\) are nonnegative combinations of the DCF and CCF cost
polynomials, a square, and nonnegative remainders. The rows
\(r_3,r_4\) have nonnegative coefficients. Lean checks the row
decompositions, the physical relabelings and the full factor identity.
[Lean theorem](SixChamberCompression.lean) · [Original calculation](HoldenPrincipalProjection.md)

Reproduce the generated source with
`python -B -OO SixChamberCompression.py SixChamberCompression.lean`.
[Generator](SixChamberCompression.py)
