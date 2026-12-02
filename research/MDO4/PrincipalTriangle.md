# Three principal blocks and three crossed pairs

`PrincipalTriangle.budgetOn` verifies the canonical budget on
`{0, 1, 2, 7, 9, 12}`. A strict budget failure projects to three
positive principal masses with pair products at least one after
normalization. The seven scalar charts cover this projection.
[Budget theorem](PrincipalTriangle.lean) · [Projected domain](PrincipalTriangleDomain.lean)

Scale the last three coefficients by (t>0). The three integer
determinant checks for row 10 give the signed square identity.
For the signed matching factor, the packed integer masks give a
positive constant and nonnegative coefficients in degrees one
through four on each projected chart. The degree-five coefficient
is the positive crossed factor (def(de+df+ef)) times
\[
a^2+b^2+c^2-2ab-2ac-2bc.
\]
A positive root forces this expression to be negative. The Heron
identity then gives the strict triangle inequalities for
((\sqrt a,\sqrt b,\sqrt c)), and the single sign transition gives a
unique simple positive root on each such ray. [Sign checks](PrincipalTriangleCertificate.lean) · [Real charts](PrincipalTriangleCharts.lean)

The admissible triangle domain is path connected. With normalized
principal masses held fixed, shrinking the three square roots
preserves the strict budget and the triangle inequalities. Shrink
into the region where every square root is less than (1/2).
This region is convex and the unit masses satisfy every strict
budget there. The positive crossed directions form a convex
parameter domain as well.

At a matching root the quadratic height invariant is positive.
If all principal coefficients are at most one, this follows
directly from its quadratic formula. When (a>1), the principal
projection makes (b+c<1), and nonpositive height would force
(d+f<a-1). The height chart gives a positive matching factor on
that range. Cyclic rotation of the coordinates handles (b>1)
and (c>1). [Height and root graph](PrincipalTriangleRoots.lean)

At the reference ((1/2,1/2,1/2,12,12,12)) the normalized Hessian
has a negative degree-two characteristic coefficient. The exact
integral congruences at crossing scales eleven and thirteen give
cleared Hessian negative indices seven and five. The connected
radial-root criterion applies at every candidate, excludes its
complex matching lift and yields the original budget.
[Inertia seeds](PrincipalTriangleSeed.lean) · [Radial criterion](HessianRadialFamily.lean)
