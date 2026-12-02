# Matching constraints for rank-two score matrices

Let \(A\) be a complex four-by-four matrix of rank at most two. Write
\(z_\sigma=\prod_i A_{i,\sigma(i)}\), and let \(z\) be its fourteen
basis coordinates from [SpectralMatching.lean](SpectralMatching.lean).
The Lean theorem `hessian_coordinates_of_rank_le_two` gives
\(H(z)z=0\) directly for this matrix. This includes matrices at the
boundary of the finite spectrum chart.

For a matrix over a commutative ring, each coordinate of \(H(z)z\)
is a polynomial combination of the three-by-three minors. The
certificates in `minorQuadrics` use 32 signed terms, each a minor
times a degree-five entry monomial, with a common factor of two.
For example, coordinate 3 in zero-based order is twice
\(A_{01}A_{10}A_{21}A_{32}A_{33}\) times the minor omitting row 3 and
column 1. Lean checks the polynomial identities over an arbitrary
commutative ring. Over a field, a nonzero such minor would have rank
three, and taking a submatrix cannot increase rank.
[Exact identities](SpectralCubic.lean)

The same minors verify the interpolation of all twenty-four
permutation products from the fourteen basis values. With
\(K(x)=x^TH(\mathbf1)x\), the checker identifies \(K\) with the
alternating sum of the squares of the twenty-four interpolated values.
Polarizing \(H(z)z=0\) gives \(K(z)=0\). Taking the real part of
this alternating sum and using
\(2(\Re v)^2=\Re(v^2)+|v|^2\) gives
\[
2K(\Re z)=\det\bigl(|A_{ij}|^2\bigr).
\]
The public theorem is `quadratic_re_eq_det_normSq`.
[Spectral equation at vanishing quadratic height](HoldenAxes.md)

If \(z=x+iy\), then \(H(x)y=0\) and \(H(x)x=H(y)y\).
The real cubic vanishes at \(x\) and its Hessian is singular.
Write \(C(x)=x^TH(x)x\). The shift identity is
\(C(M\mathbf1-g)=3M K(g)-C(g)\), for an arbitrary vector \(g\).
For a differentiable curve \(x(s)\), the
checked derivative of \(C(x(s))\) in the tangent direction \(d\) is
\(3x(s)^TH(d)x(s)\). If the curve lies locally on the cubic,
then the matching quadrics give
\[
y^TH(d)y=x(s)^TH(d)x(s)=0.
\]
Definiteness on \(\ker H(x(s))\) forces \(y=0\) and contradicts
\(K(x(s))\ne0\). This is `no_matching_lift_of_cubic_curve`.
For a specified direction, `no_matching_lift_of_definite_tangent`
takes the polarized tangent equality directly.
[Cubic tangent argument](HoldenTangent.md)

The degree-nine square-root polynomial, the rank bound at its general
algebraic roots, and the inertia comparisons used to verify definiteness
are proved separately in the written argument.
[Matching polynomial](IsoclinicGlobalClassical.md) · [Hessian rank and sign](HoldenFiveCycles.md)
