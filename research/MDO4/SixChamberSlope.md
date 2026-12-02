# The affine-slope six-axis section

Row 72 has ordinary axes `(0,3,5,7,10,11)`, with coefficients
\((a,b,c,d,e,f)\). Its normalized matching polynomial factors as
\(P(R_0+dD)\). The factor \(P\) has a positive constant and
nonnegative coefficients, and \(R_0\) is a positive divisor of the
five-axis restriction with \(d=0\).

The remaining claim is \(D\ge0\). The scalar proof uses the actual
unitary DCF and CCF costs
\(c+e-ace\ge0\) and \((1+b)(1+c)+f(1-bc)>0\).
In the final region the possible negative coefficient from the last
crossed cost is paid by the CCF bound after multiplication by the
positive (bc-1\). All sign comparisons also apply when ordinary
coordinates vanish.
[Slope proof](SixSlopeScalar.lean) · [Original exact calculation](HoldenChambersSlope.md)

Lean checks the full factorization, the lower-dimensional divisor, and
the physical relabeling of the cost inequalities. Reproduce the
generated source with `python -B -OO SixChamberSlope.py SixChamberSlope.lean`.
[Lean theorem](SixChamberSlope.lean) · [Generator](SixChamberSlope.py)
