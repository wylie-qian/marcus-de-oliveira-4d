# A direct sign proof for six-axis row 35

The ordinary axes are `(0,1,3,7,9,12)`, in coefficient order
\((a,b,c,d,e,f)\). Put \(u=1-ab\). The genuine principal projection
gives \(0<u\le1\), and DCF on axes `(0,3,9)` gives the nonnegative
polynomial \(v=u(c+e)-ace\) after clearing the projected denominator.

The matching polynomial has a coefficientwise positive factor and a
quotient that is affine in each of \(d,f\). The four coefficients of
that quotient are polynomials in the remaining coordinates, \(u\),
\(1-u\) and \(v\), with nonnegative coefficients after collecting two
squares. The term \(u(1+c)\) in the constant coefficient supplies
strict positivity, including when ordinary coefficients vanish.
[Scalar decomposition](SixHarmonicPairScalar.lean)

The fixed Lean checker verifies the exact factorization and the
evaluation identity for the quotient. The original harmonic chart
calculation gives a complementary verification of the same support.
[Lean theorem](SixHarmonicPair.lean) · [Original calculation](HoldenHarmonicProjection.md)

Reproduce the generated source with
`python -B -OO SixHarmonicPair.py SixHarmonicPair.lean`.
[Generator](SixHarmonicPair.py)
