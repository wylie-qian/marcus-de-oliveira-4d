# The `2143, 4312` principal and crossed pair

Let \(g=e+xT_0+yT_9\) with \(x,y\ge0\) in the canonical budget coordinates.
Axis 0 is the `2143` principal block and axis 9 is the `4312` crossed
block. The matching invariants of this slice are
\[
K(g)=2k,\qquad C(g)=6p,\qquad k=1+y-xy,\qquad p=1+y.
\]
If \(g\) comes from a rank-at-most-two score matrix at normalized height
\(m\), its cubic equation forces \(km=p\). As \(p>0\), this forces
\(k\ne0\), and its singular matching Hessian would give a singular matrix
\[
A=pH(\mathbf1)-kH(g)=kH(m\mathbf1-g).
\]

Two stored integer matrices give a block upper triangular form of \(A\)
by left and right multiplication. Lean checks the required entries of
four integer matrix products for the reference Hessian, height direction,
and the two axis directions. These products give the real-parameter form
by linearity. Its four diagonal blocks have sizes \(5,2,6,1\). With
\(q=x^2y+xy+x+y+1\), their determinants are
\[
(4k)^5,\qquad 4^2 kq,\qquad 4^6 p k^5 q,\qquad 4pk.
\]
The diagonal block determinants follow from Laplace expansion in sizes
at most six. All four are nonzero, since \(p,q>0\) and \(k\ne0\). Their
product is the determinant of the transformed matrix, which forces
\(A\) to be nonsingular.

The contradiction proves `BudgetOn S` for every \(S\subseteq\{0,9\}\),
including the single-axis and empty supports. The same conclusion holds
for their canonical stabilizer translates.

[Lean proof](BudgetPrincipalCross.lean)
