# Reserving disjoint singleton and crossed-pair costs

The seven-contact class with positive ordinary axes
\((0,3,4,5,9,10)\) satisfies the support inequality for every
four-dimensional unitary. In this order write \(a,b,c,d,e,f>0\)
for the coefficients. Let \(A,X,Y,Z,F,G\) be the corresponding
nonnegative roots of the six block masses. The strict failure
budget has
\[
a A^2+b X^2+cY^2+dZ^2+eF^2+fG^2<2\tau,\qquad
-2\tau=\mathbb E_U e_+ .
\]
The compatible DCF bounds are
\[
\tau\le A(X+F),\qquad \tau\le A(Y+F),\qquad
\tau\le A(Z+G).
\]
The verifier checks their labels using the exceptional gap's stabilizer.
[Unitary cost bounds](HoldenTriples.md)

## Transfer singleton costs to one crossed pair

Put \(X_0=\min(X,Y)\). The DFF bound is
\(2\tau\le A^2+2A(F+G)+2FG\). Replace \(G\) by \(\min(G,X_0)\).
If the new root is \(X_0\), the right side is at least
\(2A(F+X_0)\ge2\tau\) by the first two DCF bounds. The new cost
with coefficient \(f+b+c\) on the clipped root is at most the
original cost. The positive ordinary and spectral DFF
polynomials thus apply after replacing \(f\) by \(f+b+c\).
The same construction applies to either singleton separately.
More generally the verifier requires the stated DCF bound for
every transferred singleton and tests one clipped crossed root at a time.
[DFF polynomials and clipping](HoldenSixTwoSingletons.md)

## Add two harmonic lower bounds

Set \(s=b+c\) and choose \(\theta=n/k\) with \(0<\theta\le1\).
The two disjoint parts of the cost are
\(bX^2+cY^2+\theta e F^2\) and \(dZ^2+\theta fG^2\).
Weighted Cauchy–Schwarz and the DCF bounds give
\[
 A^2(bX^2+cY^2+\theta eF^2)\ge
     \frac{s\theta e}{s+\theta e}\,\tau^2,\qquad
 A^2(dZ^2+\theta fG^2)\ge
     \frac{d\theta f}{d+\theta f}\,\tau^2 .
\]
The groups use different singleton axes and different crossed axes,
so both costs can be reserved together. Add the bounds and use the
arithmetic-geometric mean inequality with \(aA^2\).
The strict budget then gives
\[
1-a\left(\frac{s\theta e}{s+\theta e}+
          \frac{d\theta f}{d+\theta f}\right)>0.
\]
The generator clears the denominators \(ks+ne\) and \(kd+nf\).
If one of these denominators vanishes on the boundary of the
coefficient region, its cleared polynomial is zero and remains
nonnegative. The certificate uses \(\theta=1\) and \(\theta=2/3\).
[Single-group harmonic projection](HoldenPrincipalProjection.md)

## Exact positivity

The matching polynomial divided by its positive integer content is
a coefficientwise nonnegative remainder plus 150 positive rational
multiples of monomials times the listed generators. The other
generators are the earlier ordinary and shifted costs, squares,
proper-slice factors and products. The one proper slice of size five
is \((0,3,4,9,10)\), already proved positive by the first chamber
checker. The strict constant test gives \(Q>0\) on the entire
strict budget. Every spectral gap has \(Q=0\), so this proves support.
[Earlier chamber proof](HoldenChambers.md) · [Exact checker](HoldenChambersDisjoint.py) · [Rational data](HoldenChambersDisjoint.json)
