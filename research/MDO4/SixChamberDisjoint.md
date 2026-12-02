# The disjoint six-axis budget

Row 57 has ordinary axes `(0,3,4,5,9,10)`. Write their nonnegative
coefficients as \((a,b,c,d,e,f)\), and write \(A,F,G\) for the
nonnegative roots of the costs at axes 0, 9 and 10.

For the shifted crossed-pair polynomials, choose a singleton root
\(Y\) at axis 3 or 4. The appropriate DCF inequality gives
\(\tau\le A(Y+F)\). Replacing \(G\) by \(\min(G,Y)\) preserves the
DFF bound. It moves the weight of the chosen singleton, or both
singleton weights when \(Y\) is their smaller root, to the last
crossed coefficient. The spectral polynomial follows from the same
strict crossed-pair cost polynomial.

For the disjoint harmonic bound take \(Y\) to be the smaller of the
first two singleton roots and \(Z\) to be the third singleton root.
The second DCF inequality gives \(\tau\le A(Z+G)\). For
\(s=b+c\) and \(0<\theta=n/k\le1\), the two disjoint costs imply
\[
1>a\left(\frac{s\theta e}{s+\theta e}+
          \frac{d\theta f}{d+\theta f}\right).
\]
Here the strict budget applies after discarding the unused fractions
of the two crossed costs. Clearing the two denominators yields the
certified nonnegative generator. If a denominator is zero, its two
nonnegative summands vanish and the generator is zero as well.
[Scalar bounds](SixDisjointCosts.lean)

The original-coordinate polynomial certificate combines these bounds
with already certified face and cost polynomials. Its positive anchor
applies also when ordinary coefficients vanish.
[Lean theorem](SixChamberDisjoint.lean) · [Source certificate](HoldenChambersDisjoint.md)

Both generated Lean modules can be reproduced with
`python -B -OO SixChamberDisjoint.py MODULE MODULE.lean`.
[Generator](SixChamberDisjoint.py)
