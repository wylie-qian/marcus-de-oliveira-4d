# A principal block and five four-cycles

`MixedPrincipal.budgetOn` verifies the canonical budget on the exact support
`{0, 7, 8, 9, 10, 11}`. The gap has principal coefficient (a) and crossed
coefficients (u=(b,c,d,e,f)>0). The three integer determinant checks for row
87 identify the section eliminant with (-432 q_u(a)^2).
[Budget theorem](MixedPrincipal.lean) · [Integer checks](SixKroneckerBatch87.lean)

Write (q_u(a)=A(u)+B(u)a+C(u)a^2). Sparse integer identities give

\[
A=P_0(P_0-4bcdef),\qquad B>0,\qquad q_u(1)>0.
\]

With (D=d+e) and (k_0=(1+b+c)(1+d+e+f)+(d+e)f), the quadratic
height invariant is (K=2(k_0-aD)). The integer numerator of
(q_u(k_0/D)) factors into two polynomials with strictly positive
coefficients. In particular (k_0/D>1) and the matching factor is
strictly positive there. [Integer identities](MixedPrincipalData.lean)

Every root with (0\le a<1) lies above the connected domain
(P_0\le4bcdef). The secant factor (B+C(a+r)) at a root (r) in
that interval is positive for (a\in[0,1]). For (C\ge0) this follows
from (B>0). For (C<0) it follows from the value at (a=1).
The low root is unique, simple and continuous, including at (a=0),
and has (K>0).

Every root above one has (C<0). The polynomial (q_u(1+t)) then has
one simple positive root in (t), beyond the height cut. This branch
has (K<0). To see that its parameter domain is connected, normalize
the ratio (d:e) and scale (d,e) together. The coefficients of (C)
with combined degree one or two are positive and those with degree
three or four are negative. There is a unique continuous threshold
in this scale. The region (C<0) is a continuous image of the
positive orthant, using the threshold plus a positive margin as the
common scale. [Scale threshold](MixedPrincipalThreshold.lean) · [Root graphs](MixedPrincipalRoots.lean)

The low reference is ((0,2,2,2,2,5/3)) and the high reference is
((176/7,1,1,3,3,1)). Displace the principal coefficient from its root
as (a=r-t). There are no other roots or height zeros for (0<|t|<1)
at either reference. The cleared Hessian negative indices at
(t=-1/2,1/2) are (7,9) on the low branch and (5,7) on the high
branch. These exact integral congruences and the respective negative
principal minors propagate the cubic tangent exclusion along each
connected graph. The absence of matching lifts gives the original
budget inequality. [Inertia seeds](MixedPrincipalSeed.lean) · [Reference signs](HessianReferenceData.lean) · [Connected family](HessianMatchingFamily.lean)
