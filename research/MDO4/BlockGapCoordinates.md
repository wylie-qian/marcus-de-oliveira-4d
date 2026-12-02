# Coordinates for the canonical exceptional gap

Let \(K\) be the real span of the unordered block indicators
\(\mathbf 1_{\sigma(I)=J}\) on the 24 permutations. Let \(e\) be the
plus-sign Holden exceptional ray centered at the identity. Its 13 zero
permutations \(s_i\) are ordered as in the finite support tests. For each
\(s_i\) the corresponding block indicator \(T_i\) obeys
\(T_i(s_j)=\delta_{ij}\).
[Block cone](BlockCone.py) · [Coordinate order](IsoclinicGlobal.py)

The matching interpolation from 14 coordinates is injective and has
image \(K\). Each block indicator is a rank-at-most-two matching vector.
For the block \(I,J\), take the matrix whose \((r,c)\) entry is one when
\(r\in I\) and \(c\in J\) have the same truth value, and zero otherwise.
It is the sum of two matrices of rank at most one, and each permutation product is
one exactly when \(\sigma(I)=J\). In the other direction, the identity
and the 13 zero permutations reconstruct every interpolated matching
vector by
\[
 g=\mu e+\sum_i g(s_i)T_i,\qquad
 \mu=\frac{g(\mathrm{id})-\sum_i g(s_i)T_i(\mathrm{id})}{2}.
\]
The reconstruction is checked on the 14 integer interpolation basis
vectors and extended by linearity. The coefficients are unique since
\(e(\mathrm{id})=2\) and the \(T_i\) restrict to the coordinate
indicators on the zeros of \(e\). The plus-sign ray used here is the
conjugate of the reference ray in `SpectralOrbit` by the transposition
of the second and third labels.
[Matching interpolation](SpectralCubic.lean) · [Reference ray](SpectralOrbit.lean) · [Lean coordinates](BlockGapCoordinates.lean)

For a complex rank-at-most-two score matrix \(A\), the gap
\(g_\sigma=M-\Re\prod_r A_{r,\sigma(r)}\) belongs to \(K\).
The original lifted gap has this form with the four rows
\(c,\ 1+c,\ \alpha+\beta c,\ 1\), using the coefficients
\(\alpha,\beta\) of its real linear functional.
[Rank-two gaps and lifted scores](BlockGapCoordinates.lean) · [Functional coefficients](SpectralContact.lean)

Once the negative exceptional ray has been selected and relabeled to
\(e\), take a nonnegative gap with \(\mathbb E_U g<0\) and
\(\mathbb E_U e<0\). Write \(C_i=\mathbb E_U T_i\). Each \(C_i\) is
nonnegative by the squared-minor block identity. Consequently
\(\mu>0\), and the coordinates \(x_i=g(s_i)/\mu\) satisfy the strict
budget
\[
 g=\mu\left(e+\sum_i x_i T_i\right),\qquad
 x_i\ge0,\qquad
 \sum_i x_i C_i<-\mathbb E_U e .
\]
Outside the zeros of \(e\) the gap is strictly positive. At \(s_i\)
it equals \(\mu x_i\). Hence the number of zero permutations plus
the number of positive axes is exactly thirteen. Seven or more
contacts leave at most six positive axes. The same normalization is
used by the finite support tests.
[Signed block identity](PairMarginal.lean) · [Finite support tests](ContactBudgets.md)

The Lean entry point for a gap in \(K\) is
`BlockGapCoordinates.seven_contact_budget_of_gap`. For the lifted
scores it is `BlockGapCoordinates.seven_contact_budget`, which also
uses the signed mass-one identity. The choice of a negative
exceptional ray and the support tests on the remaining axes are
separate steps of the reduction.
