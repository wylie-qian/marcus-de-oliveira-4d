# True-unitary bounds for six facets of the witness spectrum

The four nodes in [QuaternionFacet.json](QuaternionFacet.json) are

\[
\frac{7775+8605i}{10000},\quad \frac{3449}{10000},\quad
\frac{-4558-2206i}{10000},\quad \frac{-1395+566i}{10000}.
\]

There are 71 facets. The six here are numbered by the lexicographic order of
the primitive integer planes. Contacts use one-based permutation codes.

| Facet | Contact permutations |
| --- | --- |
| 53 | `2143`, `2413`, `2431`, `4213` |
| 60 | `2413`, `2431`, `3124`, `4213` |
| 64 | `2413`, `3421`, `4123`, `4213` |
| 69 | `2413`, `3124`, `3421`, `4213` |
| 70 | `2413`, `3124`, `3142`, `3421` |
| 71 | `2413`, `3142`, `3421`, `4123` |

For facet 53 the real functional on \((\Re P,\Im P,\Re Q,\Im Q)\) has integer coefficients
\((179089552782710737,-514811884546034110,-2206758324832544000,2206698880192352000)\),
where \(P=c_{\sigma(0)}(1+c_{\sigma(1)})\) and \(Q=P c_{\sigma(2)}\).
Let \(h_\sigma\) be that score multiplied by \(10000^3\). Its maximum is
\(M=168008341433548539140354730000\). For every unitary \(U\), the signed
weights satisfy \(\sum_\sigma w_\sigma(U)h_\sigma\le M\). The same argument
applies to the five other directions recorded in the JSON. The signed law
from the nonlinear relaxation strictly exceeds the support height at 53
and 60. [RelaxedWitness.py](RelaxedWitness.py)

The full hull proof for the displayed spectrum combines these six bounds
with 65 positive quadratic certificates. [WitnessSpectrum.py](WitnessSpectrum.py)

## Quaternion polynomial

The score expands into four products of nodes over row sets \(\{0\}\),
\(\{0,1\}\), \(\{0,2\}\), and \(\{0,1,2\}\). For each such set \(I\),
the average is \(\sum_J (\prod_{j\in J}c_j)\sum_{\sigma(I)=J} w_\sigma(U)\).
It therefore suffices to prove the inequality on real orthogonal matrices by
[`exists_two_real_block_laws`](RealSupport.lean). For a real orthogonal matrix,
row sign changes preserve every weight because the product of the selected
entries and the determinant change by the same sign. We may thus take the
determinant to be one.

Identify the real coordinates with the quaternion basis \((1,i,j,k)\). For unit
quaternions \(q,r\), let \(A(q,r)\) be the matrix of \(y\mapsto qy\bar r\).
Every orientation-preserving orthogonal matrix has this form. Indeed, the
reflection perpendicular to a unit quaternion \(u\) is
\(S_u(y)=y-2\langle y,u\rangle u=-u\bar y u\), as follows from
\(u\bar y+y\bar u=2\langle y,u\rangle\) and \(\bar u u=1\).
Given two distinct unit vectors \(x,e\), the reflection perpendicular to
\((x-e)/\|x-e\|\) sends \(x\) to \(e\). Apply this to the matrix columns in
order. At each step the normal is perpendicular to the columns already fixed.
This writes any orthogonal matrix as a product of at most four reflections.
The determinant-one condition gives an even number, and consecutive pairs
compose as \(S_uS_v(y)=(u\bar v)y(\bar v u)\). Quaternion norm multiplicativity
keeps both factors unit under composition.

For arbitrary \(q,r\), set \(R=(\sum q_i^2)(\sum r_j^2)\) and form the
bihomogeneous polynomial

\[
G(q,r)=R\sum_{\sigma\in S_4}\operatorname{sgn}(\sigma)
 (M-h_\sigma)\prod_i A(q,r)_{i,\sigma(i)}.
\]

When \(A(q,r)\) is the determinant-one orthogonal matrix above, \(R=1\) and
the sum equals its signed support gap. This follows directly from the
determinant expansion, using \(\sum_\sigma w_\sigma=1\).

## Exact Gram identities

[QuaternionFacet.py](QuaternionFacet.py) verifies for each facet that
\(G=\sum_{b=1}^{32} v_b^{\mathsf T} Q_b v_b\), expanding and comparing every
coefficient. Each vector \(v_b\) contains integer polynomials of bidegree
\((3,3)\). Its basis is reconstructed using four simultaneous signed
permutations of \((q,r)\) by quaternionic multiplication with \(i,j\) on the
left and right, and the exchange \(q\leftrightarrow r\). Exact row reduction
imposes vanishing at the contact permutations and along rotation arcs joining
contacts related by transpositions. The whole polynomial identity is checked
after reconstruction, so its validity depends only on that final equality
and the matrix checks.

The compressed JSON gives the rational symmetric matrices \(Q_b\) by
integer upper triangles and sparse integer corrections in row order. Given
its integer fields \(S,D,E,u_k,\delta_k\), the decoded entry is
\((SEu_k+\delta_k)/(DE)\). Fraction-free elimination tests all leading
principal minors, establishing positive definiteness by Sylvester's criterion.
The script independently verifies all six planes, 192 matrices, and every
coefficient identity. Run from this directory with
`python -E -s -B -OO QuaternionFacet.py`.

Certificate discovery used Python 3.12.14, NumPy 2.3.5, SciPy 1.18.1,
SymPy 1.14.0, CVXPY 1.9.4, and Clarabel 0.11.1 on Windows 11. The semidefinite
optimizer located positive definite candidate matrices. Exact rational
correction against the coefficient equations yielded the matrices in the
JSON. The exact verification uses only the Python standard library. The
combined `python -E -s -B -OO WitnessSpectrum.py` check took about 7.65 seconds
on that workspace. The group coverage and transfer of a nonnegative gap to a
complex-unitary support bound are checked with Lean 4.33.1.
[QuaternionCover.lean](QuaternionCover.lean) · [QuaternionFacet.lean](QuaternionFacet.lean)

## Stability of the six quaternion bounds

The same data give 20 checked linear identities for each of the six facets,
one for every permutation outside its contact set. Each expresses its polynomial
\(R\operatorname{sgn}(\sigma)\prod_i A_{i,\sigma(i)}\) as a linear combination
of products of two coordinates from a common \(v_b\). Thus any change of the
20 noncontact gaps lifts linearly to symmetric perturbations of the matrices
\(Q_b\). An off-diagonal product coefficient is assigned equally to its two
symmetric matrix entries. All 32 matrices are positive definite, so their
perturbations remain positive definite for sufficiently small gap changes.

For each of these planes the four lifted contact points are affinely independent
and the other 20 points have strict gaps. The same four permutations define
a supporting facet on an open neighborhood of the given spectrum. Take its
normal from the signed minors of the three contact differences and orient it
continuously at the displayed spectrum. The permuted scores and the gaps are
then continuous, with zero gaps still assigned to the four contacts. The
linear lifts give all six true-unitary bounds on a common open neighborhood
of the spectrum. Separate rank checks and supplementary quadratic certificates
establish persistence of the other 65 facets. The fixed relaxed law continues
to exceed the two transported heights for facets 53 and 60 by continuity of
its strict excesses. [Full neighborhood proof](WitnessNeighborhood.md)
