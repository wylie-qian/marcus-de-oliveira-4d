# Positive factors from proper contact slices

The exact certificates cover fourteen further five-axis classes and
nine further six-axis classes. They use the ordinary block
coordinates \(g=e+\sum_i x_i T_i\) with nonnegative \(x_i\), and the
strict failure budget \(\sum_i x_i\mathbb E_U T_i<2\tau\), where
\(\tau=-\mathbb E_U e/2>0\). The checked matching polynomial \(Q\)
vanishes on every true spectral gap. [Spectral equation](HoldenAxes.md)

Deletion and scaling toward the origin preserve the strict budget
because all block masses are nonnegative. If \(Q\) is strictly
positive on a proper slice under that budget, each of its polynomial
factors with positive constant also stays strictly positive there.
Otherwise that factor would have a zero along the segment from the
origin, so the restricted \(Q\) would vanish. The other generators
are \(1-x_i\sum_{j\in J}x_j\), with \(i\) and \(J\) disjoint principal
axes, and products of already positive generators.
[Principal budget](PrincipalBudget.lean) · [Four-axis results](HoldenFourAxes.md)

For every factor \(F\) of a target restriction the data give
\[
 F=R+\sum_\alpha c_\alpha x^\alpha G_\alpha,\qquad c_\alpha>0 ,
\]
where \(R\) has nonnegative coefficients and \(G_\alpha\) is a
positive generator. Since \(F(0)>0\), either \(R\) has a positive
constant or some term has \(\alpha=0\). This gives strict positivity
throughout the budget, including points with zero coordinates.
The polynomial identities therefore exclude spectral violations on
the listed supports.

HiGHS supplied candidate coefficients. The verifier checks the
identities using exact integers and rational numbers. It checks
proper-slice divisibility against independently interpolated
coefficients, verifies that all slice dependencies have already
been proved, multiplies the proposed target factors, and checks the
coefficientwise remainder. The data encode an exponent tuple as
its base-ten digits in local axis order, padding leading zeroes.
The target and generator polynomials have total degree at most
nine. [Verifier](HoldenSubface.py) · [Certificate data](HoldenSubface.json)
