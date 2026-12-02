# The tangent form at a matching root

Let \(h(t)\) be a differentiable curve on the matching cubic, and
write \(x=h(0)\) and \(d=h'(0)\). Suppose \(x+iy\) satisfies the
complex matching quadrics. Their real and imaginary parts give
\[
H(x)y=0,\qquad H(y)y=H(x)x.
\]
The Hessians are symmetric and \(u^TH(v)w\) is symmetric in its
three arguments. Contracting with \(d\) therefore gives
\[
y^TH(d)y=x^TH(d)x=\tfrac13(C\circ h)'(0)=0.
\]
If the restricted tangent form is definite on \(\ker H(x)\),
then \(y=0\). The same polarization with the constant vector
gives \(K(y)=K(x)\), so a nonzero \(K(x)\) excludes the lift. The
complex matching quadrics hold for the products of every complex
matrix of rank at most two.
[Matching quadrics](SpectralCubic.lean) · [Tangent identity](SpectralTangent.lean)

## Checking the kernel form by determinant coefficients

Let \(A(X)\) be a real matrix polynomial. Write \(A_0,A_1\) for its
constant and linear coefficients, and suppose both are symmetric.
Suppose \(A_0\) has rank \(n-2\) and an invertible principal block
\(B\) of size \(n-2\). Order the indices so that \(B\) comes first.
If \(E\) is the upper-right block of \(A_0\), the constant matrix
\(
T=\begin{pmatrix}I&-B^{-1}E\\0&I\end{pmatrix}
\)
has determinant one. The congruence \(T^TA_0T\) is block diagonal
with upper block \(B\). Its lower block is zero by the rank
hypothesis. The last two columns of \(T\) give a basis of \(\ker A_0\).

In \(T^TA(X)T\), divide the last two columns by \(X\). Their
constant coefficients were zero, so the resulting matrix is still
polynomial. Its value at zero is block upper triangular with
diagonal blocks \(B\) and \(D=(T^TA_1T)_{22}\). Thus
\[
[X^2]\det A(X)=\det B\det D.
\]
When both the coefficient and \(\det B\) are negative, \(\det D>0\).
The symmetric two-dimensional form \(D\) is definite. The Lean proof
uses the exact identity
\[
D_{11}\,u^TDu=(D_{11}u_1+D_{12}u_2)^2+(\det D)u_2^2
\]
to obtain the required implication \(u^TDu=0\Rightarrow u=0\).
`anisotropic_of_negative_principal` implements this test for an
arbitrary size of \(B\).
[Determinant coefficient proof](SpectralTangent.lean)

## Applying the test to a polynomial gap slice

For a polynomial gap curve \(g(X)\), use the polynomial score
\(s=C(g)\mathbf1-3K(g)g\). Its cubic is identically zero by
polarization. At the root with \(K(g(0))\ne0\), it is the
height-normalized score multiplied by \(3K(g(0))\). A principal
minor of size twelve changes by a positive factor under that
rescaling. A lift rescales along with the real score, so the
polynomial tangent test excludes lifts at the normalized score.

The fraction-field calculation gives
\[
27\det H(s)=3^{14}K(g)^{12}\mathcal E(g)
\]
in every characteristic-zero integral domain. When \(K(g)=0\),
the left side vanishes because \(H(\mathbf1)\mathbf1=0\), and the
right side vanishes by its explicit factor. Thus the identity also
holds throughout the polynomial ring on which the slice is checked.
`cleared_det_of_eliminant_square` converts a certificate
\(\mathcal E(g)=-27q^2\) into the determinant identity below.
[Height eliminant](SpectralEliminant.lean) · [Fraction-field bridge](SpectralTangent.lean)

The theorem `no_matching_lift_of_simple_matching_root` takes the
slice identity
\[
\det H(s)=-3^{14}K(g)^{12}q^2
\]
and a simple root of \(q\) at zero. It obtains the negative
quadratic determinant coefficient directly from that factorization.
It combines a difference of two in the nearby negative indices
with the determinant order to obtain rank twelve. A negative
principal minor at the root then completes the tangent test.
The factorization, the two indices, and the principal-minor sign
are inputs for the given slice and root. The resulting exclusion
also applies to any nonzero real rescaling of the score of a
complex matrix of rank at most two.
[Determinant order and rank](SpectralRootOrder.lean) · [Matching-root exclusion](SpectralTangent.lean)
