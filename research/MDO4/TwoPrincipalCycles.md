# Two principal blocks and four four-cycles

`TwoPrincipalCycles.budgetOn` verifies the canonical budget on
`{0, 1, 9, 10, 11, 12}`. A strict budget violation would give (ab<1)
for the first two ordinary coefficients. A stabilizer symmetry exchanges
these coefficients and the two crossed pairs, so the proof can take
(a\ge b). The exact matching square comes from the three integer checks
for row 46. [Budget theorem](TwoPrincipalCycles.lean) · [Integer checks](SixKroneckerBatch42.lean)

The matching polynomial is strictly positive when (a,b<1) or when
(1\le a\le 1+e+f) and (ab<1). Integer sign masks verify these regions
after rational denominator clearing. The middle chart includes (a=1)
and a separate chart covers (a=1+e+f). [Sign certificates](TwoPrincipalCycleCertificate.lean) · [Real charts](TwoPrincipalCycleCharts.lean)

The remaining region has (a=1+e+f+\alpha),
(b=B/(a(1+B))), and ((c,d)=(zt,t)), with five positive parameters
((\alpha,B,z,e,f)). In the polynomial in (t), the coefficients of
degrees zero, one, and two are positive, and the degree-four coefficient
is negative. The degree-three coefficient is free. There is therefore
one continuous simple positive root over the connected positive orthant.
[Root graph](TwoPrincipalCycleRoots.lean)

The quadratic height invariant vanishes at
\[
t_*=\frac{1+e+f+b(1+\alpha)}{\alpha(1+z)}.
\]
The matching polynomial is positive there. The sign check uses the weaker
bound (b(1+\alpha)<1) with
(b=B'/((1+\alpha)(1+B'))). After cancellation the numerator of (t_*) is
((1+e+f)(1+B')+B'), and its denominator is
((1+B')\alpha(1+z)). This keeps the cleared degree at most seven in
each coordinate. The matching root lies past (t_*), so its quadratic
height invariant is negative. [Height cut](TwoPrincipalCycleCharts.lean)

The reference is ((a,b,c,d,e,f)=(4,1/8,10,10,1,1)). Its canonical
Hessian has a negative degree-two characteristic coefficient. The
cleared Hessian negative indices at crossing scales (9) and (11) are
seven and five. The connected-family argument transports this two-index
jump to each root and excludes a complex matching lift. [Inertia seeds](TwoPrincipalCycleSeed.lean) · [Reference signs](HessianReferenceData.lean) · [Radial exclusion](HessianRadialFamily.lean)
