# Two principal blocks

Let \(x,y\geq0\) be the ordinary coefficients on the first two principal
blocks. Zero coefficients are allowed. Write \(a,b\) for the two unitary
block masses and \(\tau=-\mathbb E_w[e]/2>0\). The principal-product
bound gives \(\tau^2\leq ab\). If the budget failed strictly, then
\[
4xy\,ab\leq(xa+yb)^2 < (2\tau)^2\leq 4ab.
\]
It follows that \(xy<1\). [Unitary principal-product bound](CanonicalMatrixBudget.lean)

With \(g=e+xT_0+yT_1\) and \(k=1+xy\), the matching invariants are
\(K(g)=2k\) and \(C(g)=6\). For a rank-two realization, divide its
real matching heights by the positive scale of the gap and call their
common height \(m\). The cubic constraint gives \(km=1\).
The Hessian determinant must vanish, so the matrix
\[
H(\mathbf 1)-kH(g)=kH(m\mathbf 1-g)
\]
must be singular. [Matching equations](SpectralCubic.lean)

Integer left and right changes of coordinates put this matrix into upper
block triangular form. The upper \(7\times7\) block is upper triangular
with five entries \(2k\) on its diagonal, followed by \(2(x+1)k\) and
\(2(y+1)k\). For the lower \(7\times7\) block, Lean checks its product
with a polynomial matrix equals the identity times
\(4(x+1)(y+1)(xy-1)k^3\). These factors are nonzero throughout the strict
budget region. The product identities therefore contradict singularity.
The resulting `BudgetOn` theorem covers all subsets of the representative
\(\{0,1\}\) and all supports of at most two principal blocks by the
physical stabilizer. [Lean proof](BudgetPrincipalPair.lean)
