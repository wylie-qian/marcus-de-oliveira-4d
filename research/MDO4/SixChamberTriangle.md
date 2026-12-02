# The principal and two-singleton crossed triangle budget

`SixChamberTriangle.budgetOn` is the original canonical unitary-budget
inequality on `{0,3,4,7,9,12}`. The integer section is row 63 of
`SixSectionData`, with coefficient order \((a,b,c,d,e,f)\).
The unitary costs imply the nonnegative merged DCF bound and both
positive shifted CCF bounds on \((a,b,c,e)\).

The radial calculation varies \(d,f\) by a common positive factor
and keeps \(a,b,c,e\) fixed. The integer decompositions certify a
positive constant coefficient and nonnegative linear and quadratic
coefficients. If the quartic coefficient is nonnegative, the same
decompositions give a nonnegative cubic coefficient. A positive root
therefore requires
\[
L=1+a+b+c+ab+ac+bc+e(a^2+b^2+c^2-2ab-2ac-2bc)<0.
\]
The sign change yields a unique simple positive root throughout
this region.

Write the three square roots as the sides of a triangle, and
parametrize \(e\) by its ratio to the positive lower endpoint given
by \(L=0\). Holding this ratio fixed while shrinking the sides
preserves both shifted inequalities and the weak merged inequality.
Every point can be joined to a point with each side below \(1/2\).
There the three budget bounds hold for every positive \(e\),
and the side lengths lie in a convex region.

The height denominator stays nonzero on the entire root graph by
an exact coefficient test at zero quadratic invariant. The two
crossing samples with \(d=f=7\) and \(d=f=9\) have negative
Hessian indices seven and five. These data, together with the
rank-twelve reference at \(d=f=8\), exclude a complex matching
lift throughout the connected domain.

The derivation and a separate integer checker are in
[HoldenChambersTriangle.md](HoldenChambersTriangle.md).
