# Three projected DCF/DFF six-axis sections

Rows 33, 37 and 42 have a common five-axis support `(0,1,3,9,10)`
and one further crossed coefficient \(r\). Their normalized matching
polynomials are \(P_0+rP_1+r^2P_2\). The first coefficient is the
already certified five-axis row 18 on the smaller unitary budget.

Let \((a,b,c,f,g)\) be the common coefficients and \(u=1-ab>0\).
Projecting out the second principal axis gives a strict budget at
\((a,0,c/u,f/u,g/u)\). Set \(t=b/u\); the coordinate vector used in
the polynomial check is \(z=(a,t,c/u,f/u,g/u)\). Then \(u(1+at)=1\).
If \(D\) is the largest total degree in the last four coordinates
of a coefficient polynomial, clearing \((1+at)^D\) replaces its
monomial of degree \(k\) there by the same monomial in \(z\), times
\((1+at)^{D-k}\). This identity covers zero coefficients at either
principal axis and at each crossed axis.
[Clearing identity](PrincipalNumerator.lean) · [Unitary budget](FiveDFFCosts.lean)

The six resulting numerators are nonnegative monomial combinations
of projected DCF and DFF costs, their spectral variants, the costs
after clipping the second crossed root at the singleton root, and
squared differences. Lean verifies the integer equalities and the
nonnegative remainders. The lower-dimensional anchor supplies strict
positivity, with no further subdivision of the coefficient domain.
[Generators](FiveDFFGenerators.lean) · [Rational weights](dff-projected-weights.json)

Reproduce each table with `python -B -OO SixProjectedDFF.py ROW SixProjectedDFFROW.lean`.
[Generator](SixProjectedDFF.py)
