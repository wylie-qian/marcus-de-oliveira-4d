# Positivity under the mixed three-axis budgets

Let \(m_i\) be `ordinaryCost` on the signed weights of a complex unitary
\(U\), in the order of the thirteen ordinary blocks. Write
\(2\tau=-\mathbb E_U e\) for the negative expectation of the canonical
exceptional ray. Fix nonnegative \(x,y,z\) and a strict budget
\(x m_i+y m_j+z m_k<2\tau\). All seven signed factors below are then
strictly positive. Their multipliers in `HoldenTriples.py` are positive
on the whole nonnegative orthant. `mixedPolynomial_pos` checks the
result with the actual costs and exceptional expectation.
[Lean proof](ThreeAxisPositivity.lean) · [Polynomial formulas](HoldenTriples.py)

| Axes | Permutation labels | Signed factor |
| --- | --- | --- |
| \(0,1,2\) | \(2143,3412,4321\) | \(2xyz-xy-xz-yz+1\) |
| \(0,1,3\) | \(2143,3412,1423\) | \(1+z-xy\) |
| \(0,1,7\) | \(2143,3412,3142\) | \(1-xy\) |
| \(0,1,9\) | \(2143,3412,4312\) | \(x(x+1)z-(x+z+1)(xy-1)\) |
| \(3,4,9\) | \(1423,3241,4312\) | \(xy+x+y+z+1-xyz\) |
| \(0,3,9\) | \(2143,1423,4312\) | \(x^2z-xyz+xy+xz+x+y+z+1\) |
| \(0,9,10\) | \(2143,4312,3421\) | \((x^2+x+1)(y+z)+x+1-(2x^2-x-1)yz\) |

For three principal blocks the pair-product bounds give
\(x(y+z)<1\), \(y(x+z)<1\), and \(z(x+y)<1\). If, for example,
\(x\ge 1/2\), the factor is \(1-x(y+z)+(2x-1)yz>0\).
If all three coefficients are below \(1/2\), the three pair products
are each at most \(1/4\). For the next three rows the pair-product
bound and nonnegative third cost give \(xy<1\).
[Principal product and cost bounds](CanonicalMatrixBudget.lean) · [Principal budget projection](PrincipalBudget.lean)

For \((3,4,9)\), apply `crossed_pair_cost_pos` with the crossed cost
as the distinguished mass. The conclusion is
\((1+x)(1+y)+z(1-xy)>0\). For \((0,3,9)\) with positive \(y,z\),
`unitary_dcf_reciprocal` gives \(x<1/y+1/z\), hence \(xyz<y+z\).
If either \(y\) or \(z\) is zero, the factor has only nonnegative
terms and constant one.
[Singleton and crossed bounds](CanonicalCrossedBudget.lean) · [Reciprocal bound](CanonicalMatrixBudget.lean)

For \((0,9,10)\), the same scalar budget lemma gives
\(b=(1+y)(1+z)+x(1-yz)>0\). Put \(s=y+z\),
\(D=(x-1)(2x+1)\), and \(L=2(x+1)-(x-1)s\). Its signed factor
\(f\) satisfies both identities
\[
f=(2x+1)b-xL,
\qquad
4f=L((2x+1)s+2)+D(y-z)^2.
\]
When \(x\le1\), the displayed factor in the table is positive since
\(D\le0\). For \(x>1\) the first identity applies when \(L\le0\),
and the second applies when \(L>0\). This also covers zero masses
because the scalar budget lemma uses their nonnegative square roots.
[Crossed-pair cost lemma](PrincipalBudget.lean)
