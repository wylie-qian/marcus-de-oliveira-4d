# One singleton and five four-cycles

`MixedSingleton.budgetOn` proves the canonical budget for \(\{3,7,8,9,10,11\}\). Its proof rules out all genuine rank-two complex gaps having this exact ordinary support. [Lean budget](MixedSingleton.lean)

Write \(a\) for the singleton coefficient and \(u=(b,c,d,e,f)\) for the crossed coefficients. Lean checks that the matching eliminant is \(-432q^2\) using row 101 of the signed table and its three encoded determinant evaluations. The polynomial \(q(a,u)\) has degree three in \(a\). For \(u\ge0\), each coefficient of a positive power of \(a\) is strictly positive. The constant term is

\[
q(0,u)=P_0(u)\big(P_0(u)-4bcdef\big),
\]

where \(P_0\) is a positive polynomial with square-free monomials. [Determinant checks](MixedSingletonValues.lean) · [Coefficient proofs](MixedSingletonPolynomial.lean)

For \(u>0\), the nonnegative root \(a=r(u)\) exists exactly on \(P_0(u)\le4bcdef\). Strict monotonicity gives uniqueness and continuity. The parameter domain is upward closed because \(P_0(u)/(bcdef)\) decreases coordinatewise. Two points can be joined through their componentwise maximum. The boundary includes the reference \(u=(2,2,2,2,5/3)\) with \(r(u)=0\). [Root graph](MixedSingletonRoot.lean)

The quadratic invariant \(K=2[(1+b+c)(1+d+e+f)+(d+e)f]\) is positive throughout the domain. Set \(a=r(u)-t\). Simplicity at \(t=0\) gives the squared transverse determinant factor. At the reference,

\[
q(a,u)=\tfrac{328640}{9}a+11881a^2+945a^3.
\]

This excludes other roots for \(0<|a|<1\). The cleared reference Hessians at \(a=1/2,-1/2\) have negative indices seven and nine by integral congruences to diagonal forms. The connected-root argument transports the jump of two and the negative principal minor to every root. The matching quadrics and the resulting definite tangent give the exclusion. [Reference congruences](MixedSingletonSeed.lean) · [Connected root family](HessianMatchingFamily.lean)
