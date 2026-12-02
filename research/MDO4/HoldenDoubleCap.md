# Two regions for the shared singleton DCF bounds

Row 41 has ordinary axes `(0,1,3,9,10,11)` with coefficients
\((a,b,c,f,g,h)\). Write \(u=1-ab>0\), \(t=b/u\), and
\(\delta=1+at=1/u\). Both principal projections preserve the strict
unitary budget and use the same rescaled nonprincipal coefficients
\((C,F,G,H)=(c,f,g,h)/u\). One projection keeps \(a\), the other
keeps \(b=t/\delta\). The second DCF inequality, on ordinary axes
`(1,3,11)`, gives
\[
\delta(C+H)-t C H\ge0 .
\]
The other DCF inequality uses axes `(0,3,9)`. The DFF inequality
uses `(0,9,10)`. Its shifted form clips the second crossed root
at the singleton root before moving the singleton coefficient to
the second crossed coefficient.
[Principal projection](SixChamberProjection.lean) · [DCF/DFF costs](FiveDFFCosts.lean)

## The two regions

If \(h=0\), the matching polynomial is the certified five-axis
row 18. If \(\delta-tC\ge0\), the two coefficients of \(h,h^2\)
in the matching polynomial have nonnegative signs. Their
denominator-cleared numerators in \((a,t,C,F,G)\) are nonnegative
combinations of the DCF/DFF generators, squares and
\(\delta-tC\). The five-axis constant coefficient is positive.
[Five-axis sign](FiveCompleteSigns.lean) · [Denominator-clearing identity](PrincipalNumerator.lean)
The low-region sign also has a Lean checker with hypothesis
\(bc\le 1-ab\), which is equivalent to \(\delta-tC\ge0\).
[Lean theorem](SixDoubleCapLow.lean)

For \(h>0\) and \(\ell=tC-\delta>0\), the second DCF bound gives
the exact substitution
\[
C=\frac{\delta+\ell}{t},\qquad
H=\frac{\delta C}{\ell(1+\rho)},\qquad \rho\ge0.
\]
Both \(t\) and \(\ell\) are positive in this region. The DCF and
DFF costs from the first projection still apply. The CFF generators
use the genuine CFF inequality on `(3,9,11)`. Under the first
projection, CFF and the compatible DCF inequality permit moving
\(a\) onto \(H\). Under the second projection the same argument
moves \(b\) onto \(F\), so the last generator before substituting is
\[
\delta\big[(1+H)(1+F+b)+C(1-H(F+b))\big].
\]
Each clipped cost is combined with the corresponding DCF bound on
the same unitary matrix. The spectral variants follow from the
ordinary CFF and DFF inequalities.
[CFF inequality](CanonicalCFFBudget.lean) · [Clipping identity](SixCrossedCosts.lean)

The high-region parameters and their unitary inequalities are
also verified in Lean. The Laurent chart interface proves the
denominator-clearing identity. The positive combination is then
subtracted from the cleared numerator, and a mixed-radix integer mask
checks the coefficients of the remainder in its degree box.
[High-region parameters](DoubleDCFHighParameters.lean) · [Clearing interface](LaurentSection.lean)

After clearing the positive denominators, the numerator is a
nonnegative rational combination of these generators, monomial
multiples of squares and a nonnegative coefficient remainder.
The remainder contains the strictly positive term \(t^2\). This
gives positivity at every point of the high region, including
\(\rho=0\) and zero coefficients at any other ordinary axis.
[High-region Lean sign](SixDoubleCapHigh.lean) · [All unitary budgets](SixDoubleCap.lean)

The standard-library verifier checks both regions directly from the
signed section table. The generator reproduces the two Lean high-region tables.
[Exact verifier](HoldenDoubleCap.py) · [Rational weights](double-dcf-cap.json) · [Lean generator](SixDoubleCapHigh.py)

```sh
python -B -OO HoldenDoubleCap.py
python -B -OO SixDoubleCapHigh.py --part costs SixDoubleCapHighCosts.lean
python -B -OO SixDoubleCapHigh.py SixDoubleCapHigh.lean
```
