# Density of nonzero-quadratic spectra

For a complex \(4\times4\) matrix \(A\) of rank at most two, put
\[
K(A)=\operatorname{quadratic}\bigl(\Re(\operatorname{coordinates}(A))\bigr).
\]
The rank-two matching identity gives
\(2K(A)=\det((|A_{ij}|^2)_{i,j})\).
[Matching identity](SpectralCubic.lean)

Factor \(A=LR\) through \(\mathbb C^2\), and let
\[
L_0=\begin{pmatrix}1&0\\0&1\\1&1\\1&i\end{pmatrix},
\qquad R_0=L_0^*.
\]
Interpolate each factor linearly from \(L,R\) to \(L_0,R_0\), using a real
parameter \(t\) with \(A\) at \(t=0\). Their product \(B(t)\) has rank at
most two. Its squared entry moduli along the real line are evaluations of
polynomials. For each entry take its polynomial times the polynomial with
conjugate coefficients. The determinant of this polynomial matrix is
nonzero because its value at \(t=1\) is
\[
\det\begin{pmatrix}
1&0&1&1\\0&1&1&1\\1&1&4&2\\1&1&2&4
\end{pmatrix}=4.
\]
A nonzero univariate polynomial has finitely many roots. Real
parameters avoiding these roots approach \(0\), and continuity gives
\(A\) in the closure of the rank-at-most-two matrices with \(K\ne0\).
That closure is exactly the rank-at-most-two locus.
[Lean density proof](SpectralGeneric.lean)

`spectral_eq_of_quadratic_ne_zero` extends identities between continuous
functions of the real permutation products and a continuous height
parameter. The height argument can be the maximum of the twenty-four
products or an arbitrary fixed real number. Continuity of the maximum
also covers ties.
[Lean extension theorem](SpectralGeneric.lean)
