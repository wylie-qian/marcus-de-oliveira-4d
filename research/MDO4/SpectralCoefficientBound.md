# Coefficient bounds for the matching sections

For an integral polynomial, writing it as the difference of two polynomials with nonnegative coefficients bounds every signed coefficient by their combined value at `(1,…,1)`. This bound is additive under addition and submultiplicative under multiplication. An \(n\)-square determinant with entry bound \(M\) has bound \(n!M^n\) by its signed permutation expansion. [PolynomialBounds.lean](PolynomialBounds.lean)

On \(g=e+\sum_{a=1}^s x_aT_a\), \(s\le6\), every coordinate has coefficient mass at most eight. The largest sum of absolute coefficients in one entry of the linear Hessian is fifteen, checked directly from its integral tensor. For the quadratic \(K\) and cubic \(C\) in the Lean normalization this gives bounds 188160 and 1505280. Write \(D_m=\det H(m\mathbf1-g)\) and \(W\) for the nine-dimensional compression determinant. Then

\[
6E=162K^2D_0+9CK(6D_1-2D_{-1}-3D_0-D_2)
   +9C^2(D_1+D_{-1}-2D_0)+6C^3W .
\]

This uses the cubic degree bound in the height. The four \(D_m\) have coefficient mass at most \(14!150^{14}\), and \(W\) has mass at most \(9!23520^9\). Substitution gives \(|[x^u]E|\le2^{214}\) for every exponent vector and every section with at most six axes. This uniform integer estimate supplies the signed-coefficient hypothesis of the one-point polynomial test. [SpectralCoefficientBound.lean](SpectralCoefficientBound.lean) · [KroneckerCertificate.lean](KroneckerCertificate.lean)
