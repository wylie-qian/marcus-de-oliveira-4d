# Directional coefficient bound for the matching sections

Let \(g=e+\sum_a x_a T_{I_a}\), where the selected ordinary axes \(I_a\)
are distinct. The matching Hessian and its nine-dimensional compression
depend linearly on \(g\). For each entry use the absolute constant
coefficient plus the sum of the absolute directional coefficients over
all thirteen ordinary axes. Restricting to any subset only reduces that
bound. A determinant has coefficient mass at most the product of the
column sums of these entry bounds. Indeed its absolute Leibniz sum
is bounded by the sum over all independent choices of row indices in
the columns. [Coefficient majorization](PolynomialBounds.lean)

Expanding the quadratic and cubic through their polar form gives
coefficient masses at most \(56\) and \(516\). Lean sums the absolute
pairings of the exceptional direction and the thirteen ordinary
directions to check these two constants. The column-sum products for the
height determinants, at heights \(0,1,-1,2\), are

| Height | Product |
| ---: | ---: |
| 0 | 2291405232908795904000 |
| 1 | 2646467266035748700160 |
| −1 | 38592664978436401397760 |
| 2 | 26990512166834012160000 |

The analogous product for the compression is \(999830386114560\).
Combining these bounds in the cubic interpolation formula gives
\(\lvert[x^u]E(g)\rvert \le 2^{95}\) for every coefficient. The entry
bounds, polar sums and final arithmetic inequality are checked by the
Lean kernel. [Height interpolation](SpectralCoefficientBound.md) · [Lean theorem](SharpSectionBound.lean)

`SharpSectionBoundData.checked` verifies the constants using the existing
integral basis table for the compression. The algebraic estimates are
proved separately from these finite computations. [Verified finite data](SharpSectionBoundData.lean)

For a signed section table of mass at most \(2^{16}\), every coefficient
of \(432q^2\) has absolute value at most \(432\cdot2^{32}\). Hence
twice the coefficient bound for \(E+432q^2\) is strictly below
\(2^{97}\), the base for the smaller integer evaluations.
