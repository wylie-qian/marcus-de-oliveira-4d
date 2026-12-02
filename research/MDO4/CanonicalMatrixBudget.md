# Canonical exceptional matrix bounds

Write \(\tau=-\mathbb E_U e_+/2\) for the obstruction in the canonical
gap coordinates. With \(\tau\ge0\), the product of any two distinct
principal block masses is at least \(\tau^2\). The transposition of
one-based labels \(2,3\) transforms \(e_+\) into the reference sign used
by the principal bound and exchanges the corresponding principal
blocks. The unitary and score relabeling preserves every matching
weight in the transported labels.
[Canonical gap coordinates](BlockGapCoordinates.lean) · [Joint relabeling](BlockGapRelabel.lean) · [Principal bound](SpectralOrbit.lean)

For the principal block \(12,12\), singleton \(11\), and crossed
block \(13,14\), let \(A,Y,F\) denote the nonnegative roots of their
masses. These are ordinary axes \(0,3,9\) in the finite tests. The
matrix bound is
\[
\tau\le A(Y+F).
\]
For a real orthogonal matrix the roots are respectively the absolute
values of a principal minor, a diagonal entry and a crossed minor.
[Three-axis cases](HoldenTriples.md) · [Lean bounds](CanonicalMatrixBudget.lean)

The proof writes a proper rotation as the action of two unit
quaternions. Column signs preserve the signed weights, so the
formulas also apply to the other orthogonal component. The signed
principal coordinate, diagonal coordinate and crossed coordinate
are \(A_0,Y_0,-F_0\), with the obstruction a homogeneous quartic
\(\tau\). In the tensor calculation the four Bell slots give null
triples. Their Walsh averages yield \(D=2\tau+Y_0^2\) and an auxiliary
coordinate \(u\). For \(\tau>0\), the Lorentz pairing gives
\[
D\le |uY_0+A_0F_0|,\qquad u^2>A_0^2.
\]
Choose \(s\) with the sign of \(u\) and \(s^2=u^2-A_0^2\). A symmetric
change of the first tensor index with diagonal \(k=u+s\) and
off-diagonal \(-A_0\) preserves equality of the quaternion norms
and sends the principal coordinate to zero. The homogeneous
principal inequality gives \(\tau'\le0\) there. The discriminant
scales by \((2ks)^2\) and \(Y_0'=2k(uY_0+A_0F_0)\), which gives
\(D(u^2-A_0^2)\le(uY_0+A_0F_0)^2\). Combining the two estimates
gives \(D\le Y^2+2A(Y+F)\).
[Spin and Lorentz identities](HoldenTriples.md) · [Quaternion cover](QuaternionCover.lean)

For a complex unitary, one common two-point mixture of real block
laws gives all the required masses and \(\tau\). The right side is
the sum of two geometric means of block masses, each concave, so the
same inequality holds for the mixture. Under the strict cost
\(aA^2+yY^2+fF^2<2\tau\) with \(a\ge0\) and \(y,f>0\), it gives
\(a<1/y+1/f\).
[Real block laws](RealSupport.lean) · [Reciprocal budget](PrincipalBudget.lean)
