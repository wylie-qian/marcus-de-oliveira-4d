# Real orthogonal reduction in dimension four

For every pair of complex diagonal matrices `A, B` of order four,

\[
\operatorname{conv}\{\det(A+UBU^*):U\in U(4)\}
=\operatorname{conv}\{\det(A+OBO^T):O\in O(4)\}.
\]

The four-dimensional Marcus–de Oliveira conjecture therefore reduces to the
real orthogonal case. The same reduction applies directly to the lifted H2
support test for each fixed order of the three retained rows. In fact, for
each `U` and each chosen row `k`, the entire vector of squared moduli of
minors of `U` is a convex combination of the vectors from two real orthogonal
matrices that both have row `k` equal to `(|U[k,j]|)_j`. The two matrices
and the coefficient are independent of the spectra.

The Lean proof of the common block masses is `exists_two_real_block_laws`.
Its consequence for the original H2 is `remaining_H2_iff_real_rational_support`.
The determinant range identity follows by the Cauchy–Binet expansion below.
The semidefinite dual later in this note gives a variational formulation of
the remaining bound. [RealSupport.lean](RealSupport.lean) · [CayleySupport.lean](CayleySupport.lean)

## A two-point decomposition

Right multiplication by a diagonal unitary makes row \(k\) of \(U\) equal to
\(x^T=(|U_{k,j}|)_j\). This preserves all squared moduli of minors. Choose a
real orthonormal basis of \(x^\perp\) as the columns of \(R\). In these
coordinates the other three rows form a unitary \(V\) of order three.

Write row \(i\) of \(V\) as \(a_i+\mathrm i b_i\) with \(a_i,b_i\) real, and
put \(n_i=a_i\times b_i\). The imaginary parts of column orthogonality give
\(n_0+n_1+n_2=0\). Their span therefore has dimension at most two, so a real
unit vector \(t\) perpendicular to all three exists. The projections of
\(a_i,b_i\) to \(t^\perp\) are linearly dependent, since their oriented area is
\(t\cdot n_i=0\). Their complex combination on \(t^\perp\) can be made real
by one phase for row \(i\). A row that vanishes on the plane may take any
phase. These additional left phases also preserve all squared moduli of
minors and leave row \(k\) unchanged.

The phase-adjusted \(V\) sends a real orthonormal basis of \(t^\perp\) to a real
orthonormal pair. Its image of \(t\) lies in the complex line spanned by a
real unit vector \(r\) orthogonal to that pair, and hence is \(\zeta r\) for
\(|\zeta|=1\). Extend the plane isometry to real orthogonal maps by sending
\(t\) to \(r\) and to \(-r\). Extending both back to order four gives
\(O_+\) and \(O_-\), each with row \(k\) equal to \(x^T\). If \(q=Rt\), the
phase-adjusted order-four matrix is
\[
O_+\bigl(I+(\zeta-1)qq^T\bigr),\qquad
O_-=O_+\bigl(I-2qq^T\bigr).
\]
This includes the cases of dependent or zero \(n_i\) and \(\zeta=\pm1\).

On every square submatrix a change in the scalar multiplying \(qq^T\)
changes the matrix by a rank-one term. The determinant is affine in that
scalar, since a term that replaces two columns uses proportional columns.
Set \(\alpha=(1+\zeta)/2\), \(\beta=(1-\zeta)/2\). Every minor of the
phase-adjusted \(U\) is \(\alpha\) times the corresponding minor of \(O_+\)
plus \(\beta\) times the minor of \(O_-\). The two endpoint minors are real,
\(\Re(\alpha\overline\beta)=0\), and \(|\alpha|^2+|\beta|^2=1\). Taking
squared moduli gives the claimed combination with coefficients
\(|\alpha|^2,|\beta|^2\).

For the full determinant, diagonal expansion and Cauchy–Binet give
\[
\det(A+UBU^*)
=\sum_{I\subseteq[4]}\left(\prod_{i\notin I} a_i\right)
\sum_{\substack{J\subseteq[4]\\|J|=|I|}}
|\det U[I,J]|^2\prod_{j\in J} b_j.
\]
It therefore lies on the segment between the two real orthogonal values,
for every pair of spectra, including repeated and zero entries.

The Lean bridge uses an explicit real orthogonal involution. For the
phase-adjusted row \(x^T\), it takes \((x+e_k)(x+e_k)^T/(1+x_k)-I\) on the
right. The denominator is positive and the chosen row becomes \(e_k^T\).
After applying the three-dimensional result, undoing the involution
preserves the norm of the right factor of the imaginary part.
[ThreePhase.lean](ThreePhase.lean) · [FourPhase.lean](FourPhase.lean) · [PhaseMinor.lean](PhaseMinor.lean)

## The determinant and the real Leibniz weights

Let \(d_\sigma=\operatorname{sgn}(\sigma)\overline{\det U}
\prod_i U_{i,\sigma(i)}\) and \(z_\sigma=\prod_i(a_i+b_{\sigma(i)})\).
Expanding \((A+UBU^*)U=AU+UB\) gives \(\det(A+UBU^*)=\sum_\sigma d_\sigma z_\sigma\).
Replacing \(U\) by \(\overline U\) conjugates the coefficients \(d_\sigma\).
The new matrix \(A+\overline UBU^T\) is the transpose of \(A+UBU^*\), with
the same complex spectral entries. Averaging the two expansions gives
\(\det(A+UBU^*)=\sum_\sigma \Re(d_\sigma)z_\sigma\).

Comparing coefficients of one left node \(a_k\) gives
\[
\sum_\sigma \Re(d_\sigma)\prod_{i\neq k}(a_i+b_{\sigma(i)})
= \det\big(\operatorname{diag}(a_i)_{i\neq k}+(UBU^*)_{\hat k,\hat k}\big).
\]

## Three effects of trace one

Fix the omitted row \(k\). Right multiplication by diagonal phases commutes
with \(B\) and allows \(U^*e_k=x\) with \(x\in\mathbb R^4\) and \(x_j\ge0\).
Take a real orthonormal basis of \(x^\perp\) as the columns of \(R\), and put
\(C=R^TBR\). The remaining three rows vary over the complex orthonormal bases
of this space. For such a basis \((v_0,v_1,v_2)\) in \(R\)-coordinates, the
diagonals of the compressed matrix and its adjugate have entries
\(v_i^*Cv_i\) and \(v_i^*\operatorname{adj}(C)v_i\), respectively. The adjugate
is equivariant under similarity, including at singular matrices. Both \(C\)
and its adjugate are complex symmetric.

Write \(v_i=r_i+\mathrm i s_i\), and set \(E_i=r_i r_i^T+s_i s_i^T\). The
three real symmetric matrices satisfy
\[
E_i\succeq0,\qquad \operatorname{tr}E_i=1,\qquad \sum_i E_i=I_3.
\tag{1}
\]
For every complex symmetric \(T\), the cross terms cancel and
\(v_i^*Tv_i=\operatorname{tr}(T E_i)\).

The compact convex set (1) is the convex hull of the triples of projections
onto real orthonormal bases. To see this, suppose first that every \(E_i\) has
rank at least two. The symmetric trace-zero perturbations supported on
\(\operatorname{ran}E_i\) have dimension at least two for each \(i\). Their
direct sum has dimension at least six, while the sum of the perturbations
lies in the five-dimensional space of symmetric trace-zero matrices of
order three. Choose a nonzero triple of perturbations with sum zero.
The restrictions of \(E_i\) to their ranges are positive definite, so both
signs of a sufficiently small multiple preserve (1). This rules out an
extreme point. If one \(E_i\) has rank one, it is a projection, and the other
two effects are supported on its two-dimensional orthogonal complement.
They add to the identity there, and diagonalizing one writes the pair as a
convex combination of the two orders of its orthogonal eigenprojections.
At an extreme point all three effects thus have rank one. Their sum is the
identity, which makes their unit generators an orthonormal basis. The
finite-dimensional extreme-point theorem now gives the convex hull claim.

## The H2 objective and its exact dual

Use retained rows \(0,1,2\) and omit row 3. For the nodes \(c_j\), put
\(B=\operatorname{diag}(c_j)\) and write a real functional on the lift as
\(f(P,Q)=\Re(\alpha P+\beta Q)\). Expanding the compressed determinant for
left nodes \((0,1,t)\) and comparing the constant and linear terms in \(t\)
gives the signed score
\[
\Re(\beta\det C)+\sum_{i=0}^2\operatorname{tr}(H_iE_i),\qquad
(H_0,H_1,H_2)=\big(\Re(\alpha C),\Re(\beta\operatorname{adj}C),
\Re(\alpha\operatorname{adj}C)\big).
\]
The entrywise real parts are real symmetric. The maximum at fixed \(x\)
equals the optimum over (1), by the description of its extreme points.
With \(Z\) real symmetric and \(\gamma_i\) real, an exact dual is
\[
\min_{Z,\gamma}
  \Re(\beta\det C)+\operatorname{tr}Z+\sum_i\gamma_i,
\qquad Z+\gamma_i I_3\succeq H_i\quad(0\le i\le 2).
\]
Weak duality follows by multiplying each semidefinite inequality by \(E_i\)
inside the trace and summing. Strict primal feasibility holds at \(E_i=I_3/3\),
so the finite primal optimum is attained by the dual. To prove the support
bound, the remaining dual goal is to attain objective at most
\(M=\max_\sigma f(V_\sigma)\) for every \(p_j=x_j^2\) in the probability simplex.

The dual can be written using only the original diagonal \(B\) and \(p\).
Let \(P_x=I-xx^T\), and write
\(s_d=\sum_j p_j e_d(c_0,\ldots,\widehat{c_j},\ldots,c_3)\), where \(e_d\)
is the elementary symmetric polynomial. These are the three characteristic
coefficients of \(C\), by the complementary cofactor formula for the
compression of \(zI-B\). On \(x^\perp\), the matrices \(C\) and
\(\operatorname{adj}C\) are represented in ambient coordinates by
\[
P_x B P_x,\qquad P_x B P_x B P_x-s_1P_xBP_x+s_2P_x.
\]
For positive \(p\), the substitution \(y_j=x_j v_j\) identifies this real
space with the fixed hyperplane \(\sum_j y_j=0\), with inner product matrix
\(G=\operatorname{diag}(1/p_j)\) on that hyperplane. The two matrices above
give the quadratic forms
\[
\sum_j c_j y_j^2/p_j,\qquad
\sum_j(c_j^2-s_1 c_j+s_2)y_j^2/p_j-\Big(\sum_j c_j y_j\Big)^2.
\]
In any fixed basis of the hyperplane the dual uses \(Z+\gamma_i G\succeq H_i\)
with the corresponding real forms \(H_i\), and \(\operatorname{tr}(G^{-1}Z)\)
in its objective. Hence this remaining goal has rational matrix coefficients
on the open simplex, and the boundary follows by continuity once the support
bound is proved there.

## Consequences and sources

Each of Holden's 48 obstruction functions \(h_{\pi,\epsilon}\) is linear in
the squared moduli of minors. Their maximum with zero, \(\rho\), is convex
in this vector. The two-point decomposition gives
\(\sup_{U\in U(4)}\rho(U)=\sup_{O\in O(4)}\rho(O)\). In particular Holden's
sharp real orthogonal constant extends to every unitary of order four. It is
the positive root of \(32s^3+48s^2+28s-1=0\), approximately \(0.0337211\).
[Holden, sharp orthogonal obstruction constant](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/holden-mi05-2026-09-13/report.tex)

Sharma's boundary conjecture proposes inclusion of the full boundary in the
real orthogonal boundary. The equality above is at the level of convex hulls,
which suffices for the four-dimensional inclusion problem. The variational
study of Mulero-Martínez proves support results for structured classes and
reports nonmonomial maximizers for general normal data. Shitov's compression
method proves a sufficient condition with a Hermitian assumption.
[Sharma, §9](https://www.vixra.org/pdf/1805.0355v7.pdf#page=10) · [Mulero-Martínez](https://doi.org/10.1016/j.laa.2026.03.019) · [Shitov](https://www.mathnet.ru/eng/im9292)
