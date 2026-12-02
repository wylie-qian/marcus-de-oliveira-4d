# Two charts for the three-principal DFF section

Row 4 has ordinary axes `(2,0,1,3,7,8)` in the coordinate order used
here. Write their coefficients as \((a,b,c,y,f,g)\). The genuine
three-principal bound gives \(u=1-a(b+c)>0\) and leaves a strict
budget on axes `(2,3,7,8)` with coefficients
\((a,Y,F,G)=(a,y/u,f/u,g/u)\). The DCF and DFF bounds use the
pivot axis 2, singleton axis 3 and crossed axes 7 and 8.
[Principal budget](PrincipalBudget.lean) · [Physical labels](HoldenDFFChambers.md)

Set \(t=b/u\), \(v=c/u\) and \(\delta=1+a(t+v)=1/u\). Divide the
original matching polynomial by its positive factor \(1+g\) and
clear the powers of \(\delta\) in the quotient. Its strict sign can
be checked on the following two charts.

- For \(a\ge1\), take \(a=1+s\). The exact cone bound leaves the
  entire positive four-axis slice at \(t=v=0\) as its strict anchor.
  This slice uses the enlarged budget and corresponds to four-axis
  row 28 under physical symmetry 4.
- For \(0\le a<1\), take \(a=s/(1+s)\) and clear the positive
  powers of \(1+s\). The strict anchor is the original three-principal
  slice at \(y=f=g=0\), with the same denominator clearing.

In both charts \(s\ge0\). Along with nonnegative squares, the cone
generators use the DCF polynomial, the ordinary and spectral DFF
polynomials, and the DFF polynomials after moving the singleton cost
to the second crossed coefficient. The DCF bound preserves DFF when
that crossed root is clipped at the singleton root. The large chart
also uses the positive four-axis anchor as a generator.
[Clipped DFF cost](SixDisjointCosts.lean) · [Four-axis signs](NineMaximizers.lean)

The small chart also uses the principal inequalities after clearing
\(\delta^2\). They give \(\delta^2-tv>0\),
\(\delta(1+at)-tv>0\), \(\delta(1+av)-tv>0\), and
\(\delta+(2a-1)tv>0\). The last one is the positive mixed factor of
the three-principal section. Multiplication by positive factors
preserves each of these signs.
[Three-principal mixed factor](ThreeAxisPositivity.lean)

The small chart uses 496 nonzero monomial multiples of 42 generators. All weights have common denominator 64 and the largest numerator at that denominator has 11 bits. Subtracting the strict anchor and the weighted generators leaves an integer polynomial with nonnegative coefficients after clearing this denominator. Its sign check uses 27 bits per coefficient. The earlier certificate used 631 weights and a 471-bit bound. The generated small-chart Lean source fell from 93,402 to 7,256 UTF-8 bytes. [Small-chart certificate](SixPrincipalDFFCapSmall.lean)

The checker starts from the signed row 4 table, verifies the exact
quotient and the lower divisor, and replays the two cone comparisons
in rational arithmetic. The strict anchors cover all zero ordinary
coordinates in both charts.
[Checker](HoldenPrincipalDFFCap.py) · [Rational weights](principal-dff-cap.json)

Lean verifies the same certificates by checking the coefficients after
subtracting the positive anchor and the nonnegative combination. The
quotient identity, the two anchor signs and the projected unitary costs
are also verified in Lean.
[Projected costs](SixPrincipalDFFCapParameters.lean) · [Chart cover](SixPrincipalDFFCapChart.lean) · [All unitary budgets](SixPrincipalDFFCap.lean)

```sh
python -B -OO HoldenPrincipalDFFCap.py
python -B -OO SixPrincipalDFFCapData.py SixPrincipalDFFCapData.lean
python -B -OO SixPrincipalDFFCapData.py --part large SixPrincipalDFFCapLarge.lean
python -B -OO SixPrincipalDFFCapData.py --part small SixPrincipalDFFCapSmall.lean
```
