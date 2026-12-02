# Degree of the height eliminant along an ordinary axis

[`eliminant_natDegree_alongAxis`](EliminantAxisDegree.lean) bounds the single-variable degree by six for each of the thirteen ordinary block directions. The base vector is arbitrary over any commutative ring. In particular, the other ordinary coefficients may belong to a polynomial ring.

The integer certificates use the ordinary indicators from `BlockGapCoordinates.ordinaryInt` restricted to `SpectralMatching.basisIndex`. For every such direction \(u\), a four-column factorization of \(H(u)\) and a four-by-four minor of determinant one give rank four over every field. The exact checks also give \(H(u)u=0\) and \(K(u)=0\). Polarization then makes both the matching cubic and the height quadratic affine in the axis variable.

If \(H(u)=LB\) with \(r\) columns in \(L\), the affine determinant is the determinant of the block matrix

\[
\begin{pmatrix} A&-XL\\ B&I_r\end{pmatrix}.
\]

Only the last \(r\) columns depend on \(X\). For the full height pencil we swap the two polynomial variables before applying this bound. Each height coefficient thus has ordinary-axis degree at most four.

The nine-dimensional compression has a two-column factorization on the nine axes given by two-element blocks. On the four singleton axes, let \(E\) be the nine compression columns. The certificates give a vector \(v\) with \(Ev=u\), \(v_j=1\), and \(Bu=0\). For the compressed matrices \(A=E^T H(g)E\), \(L'=E^T L\), and \(B'=BE\), symmetry of the polarized Hessian gives \(Av=L'Bg\) and \(B'v=0\). Replace column \(j\) of the augmented matrix by the linear combination with weights \((Xv,Bg)\). Its new entries are constant, and the determinant is multiplied by \(X\). The degree of the compressed determinant is therefore at most three on these four axes.

The four terms of `SpectralEliminant.eliminant` now have degree bounds \(2+4,2+4,2+4,3+3\). The Lean checks use integer decisions for the finite data and polynomial identities over the base ring for the degree arguments.
