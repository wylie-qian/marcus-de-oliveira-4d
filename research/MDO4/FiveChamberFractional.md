# Fractional costs on the last five-axis section

Row \(37\) has axes \((0,3,4,9,10)\), with ordinary coefficients
\(a,b,c,d,e\). The principal block and the first crossed pair
have the DCF bound with each singleton. For \(s=b,c,\) or \(b+c\),
the scalar witness uses the corresponding singleton root, or the
smaller root for \(b+c\). In all three cases the chosen cost is at
most the actual singleton cost.

For \(0<\theta=n/k<1\), assign the fraction \(\theta\) of the cost of
\(d\) to this singleton cost. The harmonic lower bound on that portion
allows the remaining budget to use

\[
u=1-\frac{a s\theta d}{s+\theta d},\qquad
d'=\frac{(1-\theta)d}{u},\qquad e'=\frac{e}{u}.
\]

If \(s+\theta d>0\), the original strict budget gives \(u>0\) and
the compressed budget for \(a,d',e'\) stays strict. Its DFF cost
and spectral factors are therefore positive. Write \(V=ks+nd\) and
\(W=V-nasd\). Multiplying these factors by \(kW^2\) produces the two
polynomial generators in the certificate, and Lean verifies their
nonnegativity also at \(V=0\), where the cleared polynomials vanish.
[Fractional unitary bounds](FiveFractionalBudget.lean)

The section uses the intervals \(0\le a<1\) and \(a\ge1\).
On the first, substitute \(a=t/(1+t)\) and clear the degree-dependent
power of \(1+t\). On the second, substitute \(a=1+t\). A generator
that reduces \(a\) to \(1\) there preserves the budget because the
principal mass is nonnegative. Lean checks both exact cone identities
and the positive anchors, so zero coefficients and the common
threshold \(a=1\) are covered.
[Chart proof](FiveChamberUnitInterval.lean) · [Exact section proof](FiveChamberFractional.lean)

Run `python -B -OO FiveChamberFractional.py FiveChamberFractional.lean`
to reproduce the signed tables from the chamber data.
[Generator](FiveChamberFractional.py) · [Original certificates](HoldenChambers.md)
