# The six-axis crossed-pair chamber

Row 54 has ordinary axes `(0,3,4,5,8,9)`. Its additional generators
use the CFF bound on the canonical singleton root \(Y\) and two
crossed-pair roots \(F,H\) at axes `(3,9,11)`,
\[
2\tau\le Y^2+2Y(F+H)+2FH.
\]
The real proof uses the unequal-norm quartic estimate and four ring
identities for the Hadamard transform of the eight spin coordinates.
The real-to-unitary step uses the two-real-law theorem and concavity of
the product of two square roots in their masses.
[Scalar proof](CFFQuartic.lean) · [Spin identity](CFFSpin.lean) · [Unitary bound](CanonicalCFFBudget.lean)

The shifted generator replaces \(H\) by the smaller of \(H\) and the
compatible principal root \(A\). When the new root is \(A\), the CFF
right side is at least \(2A(Y+F)\), so the DCF inequality preserves
the bound. This transfers the principal coefficient to the second
crossed coefficient. The physical stabilizer takes the three axes to
`(4,8,9)` and the four compatible axes to `(0,4,9,8)`. Lean checks
both relabelings. Nonnegative coefficients, including zero, are allowed
throughout the scalar elimination and the chamber certificate.
[Cost generators](SixCrossedCosts.lean) · [Lean theorem](SixChamberCrossed.lean)

Reproduce the two generated modules with
`python -B -OO SixChamberCrossed.py MODULE MODULE.lean`.
[Generator](SixChamberCrossed.py) · [Source certificate](HoldenChambersCrossed.md)
