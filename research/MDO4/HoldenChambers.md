# Coefficient chambers for contact budgets

The certificates exclude thirteen additional five-axis classes and
thirty-four additional six-axis classes. They use \(g=e+\sum_i x_iT_i\),
where \(T_i\) are ordinary block indicators, \(x_i\ge0\), and
\(\sum_i x_i\mathbb E_U T_i<2\tau\) is the strict failure budget.
Here \(\tau=-\mathbb E_U e/2>0\). On a true spectral gap \(Q(g)=0\).
[Gap coordinates and spectral equation](HoldenAxes.md)

## Positive cost polynomials

Write \(A,B,C,F,G\) for nonnegative square roots of the corresponding
unitary block masses. For a principal axis with coefficient \(a\),
a compatible singleton with coefficient \(b\), and a crossed pair
with coefficient \(d\), the DCF bound is \(\tau\le A(B+F)\).
The cost obeys
\[
aA^2+bB^2+dF^2\ge
2A(B+F)\sqrt{\frac{abd}{b+d}}\qquad (b+d>0).
\]
Thus \(b+d-abd\) is positive if \(b+d>0\) and nonnegative everywhere
under the strict budget. Several singleton coefficients that share
the same DCF relation can be replaced by their sum \(s\) in this
polynomial. Their cost is at least \(s\min_i B_i^2\), and
\(\tau\le A(\min_i B_i+F)\).

For a principal axis with compatible crossed pairs \(d,e\), the DFF
bound is \(2\tau\le A^2+2A(F+G)+2FG\). Hence
\[
(1+d)(1+e)+a(1-de)>0
\]
under the strict budget. Indeed a nonpositive polynomial would
give \(de>1\). The quadratic form with diagonal \(a-1,d,e\)
and off-diagonal entries \(-1\) would have nonnegative determinant
and a positive definite \(d,e\) block. Its Schur complement is
therefore nonnegative, forcing \(aA^2+dF^2+eG^2\ge2\tau\).
The three-axis result also gives the positive spectral factor
\[
1+a+(1+a+a^2)(d+e)+(1+a-2a^2)de .
\]
[Three unitary bounds and their axis symmetries](HoldenTriples.md)

For compatible singleton coefficients \(b,c\) and a crossed pair
\(d\), the CCF polynomial
\[
(1+b)(1+c)+d(1-bc)
\]
is positive under the strict budget. Otherwise
\((1+b)^{-1}+(1+c)^{-1}+d^{-1}\le1\), so Cauchy–Schwarz
would bound the cost below by \(2(B+F)(C+F)-F^2\ge2\tau\).
If a principal axis \(a\) has the DCF relation
\(\tau\le A(B+F)\) for the same \(b,d\), the same polynomial
is positive after replacing \(c\) by \(c+a\).
Replace \(C\) by \(\min(C,A)\). The cost
\(bB^2+(c+a)\min(C,A)^2+dF^2\) stays within the budget,
and the required bound \(2\tau\le 2(B+F)(\min(C,A)+F)-F^2\)
follows from CCF if \(C\le A\) and from DCF if \(A\le C\).
[Shifted singleton bound](HoldenFourAxes.md)

## Cost projections

Suppose some of the cost, apart from a retained principal term
\(aA^2\), is bounded below by \(\lambda\tau^2/A^2\) with
\(\lambda\ge0\). The strict budget implies \(u=1-a\lambda>0\)
by arithmetic-geometric mean. If \(R\) is the remaining cost,
\[
R<2\tau-aA^2-\lambda\tau^2/A^2
  =u(2\tau-aA^2)-\lambda(aA-\tau/A)^2.
\]
Thus the retained principal cost and \(R/u\) still obey the strict
budget. By the principal product bound, deleting other principal
axes gives this construction with \(\lambda\) their coefficient
sum. The verifier scales the surviving nonprincipal coefficients
by \(1/u\) and leaves surviving principal coefficients fixed.
Keeping the latter fixed costs at most scaling them as well.
[Principal product bound](SpectralOrbit.md) · [Principal budget](PrincipalBudget.lean)

In a DFF triple with coefficients \(a,d,e\), suppose the principal
axis and the first pair share a DCF relation with each singleton
in a set whose coefficients sum to \(s\). Allocate a fraction
\(0<\theta<1\) of the first pair's cost to those singleton axes.
The merged DCF bound and Cauchy–Schwarz give
\(\lambda=s\theta d/(s+\theta d)\) when \(s+\theta d>0\).
The two new pair coefficients are then \((1-\theta)d/u,e/u\)
and the principal coefficient is still \(a\). Either positive
DFF polynomial above can be evaluated there. For
\(\theta=n/k\), put \(V=ks+nd\) and \(W=V-nasd\), so \(u=W/V\).
The data multiply the evaluated polynomial by \(kW^2\).
This clears the denominator and gives a nonnegative polynomial
also when \(V=0\), where the cleared expression vanishes.

## Exact verification

A factor of a proved proper slice with positive constant is positive
under the same budget. Along the segment from the origin, a sign
change would give a zero of the smaller matching polynomial.
The proof uses only slices already certified with \(Q>0\).
The five-four-cycle kernel exclusion does not provide a generator.
Decreasing a coefficient in such a positive budget polynomial
also preserves its sign.
[Proper-slice factors](HoldenSubface.md)

An ordering chamber replaces the larger coefficient by the smaller
one plus a nonnegative parameter. An interval split at one uses
\(t/(1+t)\) below one and \(1+t\) at or above one. The substitution
below one clears only powers of \(1+t\). The verifier checks that
the stored chambers cover the entire original coefficient region.
Each target factor, after substitution and multiplication by a
polynomial with constant one and nonnegative coefficients, is a
nonnegative coefficient remainder plus positive rational multiples
of monomials times the stated generators. Squares and the elementary
cost polynomials that may vanish at the boundary can occur on the
right. The verifier requires a positive constant remainder or a
strictly positive generator with constant monomial multiplier.
This yields strict positivity on each chamber, including its finite
boundary.

HiGHS was used to discover the combinations. The checker recomputes
the generator polynomials, checks proper-slice divisibility and
the target factorization against the exact interpolation table,
and checks all coefficient identities with rational arithmetic.
[Verifier](HoldenChambers.py) · [Certificate data](HoldenChambers.json)
