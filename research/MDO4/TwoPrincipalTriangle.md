# The two-principal triangle budget

`TwoPrincipalTriangle.budgetOn` enforces the original canonical unitary
budget on the six axes `{0,1,3,8,9,11}`. The proof uses the square factor of
row 38 of `SixSectionData`, certified by the three exact Kronecker checks.
Write the six ordinary coefficients in that order as \((a,b,c,f,d,g)\).

The principal product and the actual DCF inequalities give
\(u=1-ab>0\), \(a<u/c+u/d\), and \(b<u/c+u/g\). With \(a\ge b\) there
are three reciprocal ranges for \(u/c\). Each divides again according to
whether \(a<1\), giving six rational charts. The coefficient tests
separate the three powers of \(f\), which is free in every chart.
The three coefficients in \(f\) are nonnegative after positive
denominator clearing, with a positive constant coefficient guaranteed
by a monomial in each chart. The last radial coefficient is proportional
to \(a^2+b^2+c^2-2ab-2ac-2bc\). A root under the strict budget must
therefore satisfy the strict triangle inequalities on the square roots.

For the root family set \(p=y/(1+y)\),
\(a=p(1+x)\), \(b=p/(1+x)\), and
\(c=p[x^2/(1+x)+4v/(1+v)]\), with \(x\ge0\) and \(y,v>0\).
These parameters cover the ordered positive triangles with \(ab<1\).
The parameter space, including the three positive crossed coordinates,
is convex. Along common radial scaling of \(f,d,g\), the constant
coefficient is positive, the coefficients of degrees one through four
are nonnegative, and the leading coefficient of degree five is
negative. The quartic's mixed term is controlled by completing a
square for \(v<1\) and by the nonnegative discriminant complement for
\(v\ge1\).

An additional cleared chart proves positivity when \(f+g<a-1\), so
every positive radial root has a positive height denominator. At the
reference \((1/2,1/2,1/2,777/55,12,12)\) the Hessian has rank twelve.
The two cleared Hessians at radial scales \(1/2\) and \(3/2\) have
negative indices seven and five. The connected root family theorem
excludes a complex matching lift of the real heights throughout the
triangle domain. The stabilizer simultaneously exchanges \(a,b\)
and \(d,g\), covering the other order.

The analytic proof and its separate exact checker are recorded in
[`HoldenTwoPrincipalTriangle.md`](HoldenTwoPrincipalTriangle.md).
