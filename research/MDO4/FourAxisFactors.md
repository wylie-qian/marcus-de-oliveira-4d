# Positivity for the fourteen factored four-axis sections

`factoredPolynomial_pos` checks the fourteen cases of `HoldenFourAxes.py` on the strict ordinary budget of an arbitrary complex unitary. The four coefficients are nonnegative, so the result also covers the boundary where some coefficients vanish. `axes` gives the corresponding ordered embedding of the ordinary indices. [Lean module](FourAxisFactors.lean) · [Four-axis identities](HoldenFourAxes.py)

The formulas `positiveFactor`, `signedFactor` and `factoredPolynomial` work over any commutative ring. They give \(P\), \(R\) and \(PR\) in the checker's normalization \(Q=4PR\). `map_factoredPolynomial` transports the formula through a ring homomorphism, including evaluation of an integer multivariate section. [Section square interface](SectionBudget.lean)

For the nine direct reductions, dropping a nonnegative cost leaves a strict three-axis budget. The proofs use `ThreeAxisPositivity.mixedFactor_pos` on the reduced triples. Two singleton-pair triples use stabilizer elements 2 and 8 to transport the original unitary costs. The three-principal cases also use the strict bounds on a principal coefficient times the sum of the other two. [Three-axis positivity](ThreeAxisPositivity.lean) · [Stabilizer transport](BudgetSymmetry.lean)

For \((0,3,4,9)\), the two shifted singleton inequalities supply the strict signs of \(D(b,c+a,d)\) and \(D(c,b+a,d)\). The polynomial is unchanged by exchanging \(b,c\), so one can use the decomposition with the larger singleton coefficient first. [Shifted unitary bounds](CanonicalCrossedBudget.lean)

For \((0,1,9,10)\), put \(s=c+d\) and \(L=(1+a)s-2(a-1)cd\). When \(a>1\), the identities

\[
2L=s\bigl(2(1+a)-(a-1)s\bigr)+(a-1)(c-d)^2,
\quad
2C=(2a+1)L+2(1+a)-(a-1)s
\]

show that \(C>0\) forces \(L\ge0\). When \(a\le1\), the two terms defining \(L\) are nonnegative.

For \((0,3,9,10)\), let \(B=B(a,b,c)\), \(C=C(a,c,d)\) and \(T=(a^2+a+1)c+a+1\). The quadratic in \(b\) satisfies the polynomial identity

\[
TR=B\bigl((1+c)C+bT(1+d)\bigr)+ba^2cd(ac-a-c-1)^2.
\]

Both \(B,C\) are strictly positive by dropping one cost. The right side is then positive and \(T>0\). This form of the endpoint calculation applies for every sign of \(1+a-ac\).
