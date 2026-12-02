# Exact matching determinant certificates

`det_eq_of_triangular_product` works over any commutative integral domain,
including multivariate polynomial rings. To certify \(\det A=d\), give a
lower triangular \(L\), upper triangular \(U\), and the identity \(LA=U\).
The diagonal products must satisfy \(\prod_iL_{ii}\ne0\) and
\(\prod_iU_{ii}=d\prod_iL_{ii}\). The proof uses determinant
multiplicativity and cancels the nonzero diagonal product. The permuted
version accepts a row permutation and includes its sign in the check.

For the actual fourteen-coordinate matching Hessian
\(A=H(\mathbf1-e)\), the certificate uses four row swaps, with zero-based
indices \((2,6),(3,5),(4,7),(8,9)\). Their combined sign is \(+1\).
The stored tables have diagonal products \(20\) and \(-80\). Lean checks
the triangular shapes, the integer matrix product and both diagonal
products by kernel reduction. This proves \(\det A=-4\). The same module
checks \(K(e)=2\) and \(C(e)=6\), and transports the determinant to any
commutative ring.

For the `2413` contact, let \(v\) be its ordinary block indicator in
matching coordinates and \(g=e+tv\). The exact polarized coefficients
give \(K(g)=2(1+t)\) and \(C(g)=6(1+t)\). The module verifies
\(H(v)=(AB)S\) with rational matrices \(B\) of size \(14\times4\) and
\(S\) of size \(4\times14\). Then
\[
\det H(\mathbf1-g)=\det A\det(I_4-tSB)=-4(1+t)^2.
\]
The second determinant is triangular with diagonal
\((1,1+t,1+t,1)\). The identity holds in every commutative rational algebra.
Taking \(t=X\) gives a polynomial certificate. In the normalization of
`SpectralEliminant`, \(E(g)=-27[4(1+t)^2]^2\), including the point \(t=-1\)
where \(K(g)=0\). For \(t\ge0\) both \(K(g)\) and the square are nonzero,
so no matching gap of a complex rank-at-most-two matrix lies on this ray.

[Lean certificates](MatchingDetCertificate.lean)
