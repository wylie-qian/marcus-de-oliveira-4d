# Six four-cycle axes in Lean

`PureSixCycles.budgetOn` proves the canonical support budget on \(\{7,8,9,10,11,12\}\). The proof excludes genuine rank-two gaps with all six crossed coefficients positive. [Lean budget](PureSixCycles.lean)

On a positive ray \(tv\), write the signed section factor as \(q_v(t)=\sum_{j=0}^9c_j(v)t^j\). The integer table gives \(c_0=1\), \(c_j\ge0\) for \(j<6\), \(c_j\le0\) for \(j>6\), and \(c_9<0\). Thus

\[
tq_v'(t)-6q_v(t)=\sum_{j=0}^9(j-6)c_j(v)t^j<0\quad(t>0).
\]

The quotient \(q_v(t)/t^6\) is strictly decreasing. The constant and leading coefficients give existence of one positive root, and the displayed inequality makes its derivative strictly negative. The root varies continuously with the direction, including on the full convex set \(v>0\). [Table signs](PureSixCycleData.lean) · [Radial root theorem](SignedRadialRoot.lean)

The exact matching square comes from three integer determinant evaluations of row 102. At the uniform direction the root is one. The cleared Hessians at scales zero and two have negative indices seven and nine, certified by integral diagonal congruences. Uniqueness of the positive root keeps the intervening sides nonsingular, including the sample at zero with \(q_v(0)=1\). The quadratic height is positive for all nonnegative crossed costs. [Three determinant checks](SixKroneckerBatch102.lean) · [Inertia seeds](PureSixCycleSeed.lean)

The connected matching family transports the two-index jump and the negative principal minor to every positive ray root. The cubic tangent then excludes a complex matching lift at each root. The section budget theorem applies this exclusion in the original normalization. [Matching family](HessianMatchingFamily.lean) · [Section budget](HessianSectionBudget.lean)
