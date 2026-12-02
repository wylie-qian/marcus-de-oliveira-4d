# The other two canonical three-axis matrix bounds

Write \(\tau=-\mathbb E_Ue_+/2\) and let \(m_i\) be the mass of
ordinary axis \(i\) in the canonical gap coordinates. The two bounds
use the following labels.

| Inequality | Zero-based axes | One-based matching labels | Square roots |
| --- | --- | --- | --- |
| CCF | \(3,4,9\) | \(1423,3241,4312\) | \(Y=\sqrt{m_3}, Z=\sqrt{m_4}, F=\sqrt{m_9}\) |
| DFF | \(0,9,10\) | \(2143,4312,3421\) | \(A=\sqrt{m_0}, F=\sqrt{m_9}, G=\sqrt{m_{10}}\) |

For every four-dimensional unitary,
\[
2\tau\le F^2+2YZ+2F(Y+Z),\qquad
2\tau\le A^2+2A(F+G)+2FG .
\]
The CCF masses are the singleton blocks \(11,22\) and crossed block
\(13,14\). The DFF masses are principal block \(12,12\) and crossed
blocks \(13,14\) and \(13,23\).
[Lean bounds](CanonicalCrossedBudget.lean) · [Block conventions and proof](HoldenTriples.md)

For an orthogonal matrix, one pair of unit quaternions gives the
canonical obstruction and all five masses. In CCF the squared
coordinate differences of the two quaternions sum to zero. When the
absolute pair sums exceed the larger absolute diagonal contribution,
the two difference pairs have opposite signs. The square of their
difference then controls the excess by the ordered root-product
inequality. In DFF, comparison with the within-pair overlap first
bounds the expression by the square of the difference of squared
group norms. When that estimate is insufficient,
the two group imbalances each exceed \(F+G\). Squared difference
bounds on both groups and the same root-product inequality give the
required correction. These arguments use squares and polynomial
identities on the real spin coordinates.
[Spin budget coordinates](CanonicalMatrixBudget.lean) · [Scalar arguments](HoldenTriples.md)

The right sides are a linear block mass plus three geometric means.
Each geometric mean is concave, so the two-point mixture of real
block laws preserves both inequalities on complex unitaries.
[Real block law](RealSupport.lean)

For the final mixed class, simultaneous conjugations by \((12)(34)\)
and \((234)\) keep \(e_+\) fixed. They move the original DCF bound
from \((0,3,9)\) to \((0,4,9)\) and \((1,3,11)\), respectively.
The finite tables verify the permutation action and each of those
ordinary labels. Pairing the first two DCF bounds with CCF gives
the two shifted inequalities \(T(x,y+a,f)>0\) and \(T(y,x+a,f)>0\)
under the strict cost on \((0,3,4,9)\), where
\(T(x,y,f)=(1+x)(1+y)+f(1-xy)\). The entry point is
`unitary_shifted_ccf`.
[Shifted cost lemma](PrincipalBudget.lean) · [The 90 charts](HoldenChambersMixed.md)
