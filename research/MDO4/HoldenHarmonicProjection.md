# Reserving the cost of two compatible blocks

For the seven-contact supports \((0,1,2,3,4,7)\) and
\((0,1,2,3,7,10)\) the matching polynomial stays positive throughout
the strict unitary budget. Both contain the three principal axes,
singleton 3 and crossed pair 7. The singleton and crossed pair obey
the mixed unitary inequality with principal 2.
[Mixed matrix inequality](HoldenTriples.md) · [Exact coefficient checks](HoldenHarmonicProjection.py)

Let \(A,Y,F\) be the nonnegative square roots of those three masses,
in principal, singleton and crossed order. Write \(a\) for the
distinguished principal coefficient, \(b,c\) for the other principal
coefficients and \(y,f\) for the singleton and crossed coefficients.
We have \(\tau\le A(Y+F)\). Put \(h=yf/(y+f)>0\). Then
\[
 (y+f)(yY^2+fF^2)-yf(Y+F)^2=(yY-fF)^2,\qquad
 A^2(yY^2+fF^2)\ge h\tau^2 .
\]
Each other principal mass is at least \(\tau^2/A^2\). The full cost
is therefore at least \(aA^2+(b+c+h)\tau^2/A^2\), which must be
less than \(2\tau\). This gives \(a(b+c+h)<1\). The single Lean
lemma `principal_harmonic_star` proves this implication, allowing the
two other principal coefficients to vanish. [Lean proof](PrincipalBudget.lean)

With \(u=1-a(b+c)\), write
\[
h=\frac{u t}{a(1+t)},\qquad y=h(1+r),\qquad f=h(1+r)/r .
\]
All positive coefficients satisfying the bound occur. The inverse is
\(r=y/f\), \(t=ah/(u-ah)\). Substitute into the degree-nine matching
polynomial and clear the positive powers of \(a,1+t,r\). Its remaining
principal coefficients lie in the explicitly parameterized projected
cost region. Expanding on each of the seven principal chambers gives
nonnegative integer coefficients. At a boundary, the checker enumerates
which barycentric coordinates may vanish while the original principal
coefficients are all positive. In each case a positive monomial survives.
This gives strict positivity, including internal boundaries and a large
principal coefficient equal to one.
[Principal chambers](HoldenPrincipalProjection.md) · [Integer expansion](HoldenHarmonicProjection.py)

The same calculation handles the two-principal support
\((0,1,3,7,9,12)\). Use \(a,b,c,d,e,f\) in that coordinate order.
The mixed unitary bound now involves \(a,c,e\). Divide the matching
polynomial by its positive factor \(1+c+d+e+f+cf+de+df+ef\).
The quotient is affine in each of \(d,f\). The coefficient of \(df\)
is
\[
 1+a(1-ab)+ab(b+c)+ac+b^2+bc+b+c+e(a-b-c)^2.
\]
This is positive by the principal product bound \(ab<1\). Remove that
term before applying the harmonic substitution to the other terms.
On both small-principal triangles and both large-principal regions
the resulting coefficients are nonnegative and a positive monomial
survives on each boundary. [Quotient, square and chamber identities](HoldenHarmonicProjection.py)
