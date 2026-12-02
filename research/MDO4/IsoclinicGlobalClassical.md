# Arbitrary spectra at the classical rotation

The rotation \(U=L(1,4,4,4)/7\) satisfies the full support bound for every
complex rank-at-most-two \(4\times4\) matrix \(Z\). Write
\(v_\sigma=\prod_i Z_{i,\sigma i}\). Its signed Leibniz weights satisfy
\[
\sum_\sigma w_\sigma v_\sigma\in\operatorname{conv}\{v_\sigma:\sigma\in S_4\}.
\]
In particular, this gives the original determinant containment for
\(Z_{ij}=a_i+b_j\) and lifted H2 support for every ordered triple. The same
rotation has the strict common-law obstruction \(79/2401\).

The proof uses the Hessian square theorem of Howard, Millson, Snowden and
Vakil and an integer and rational arithmetic certificate. The Lean module
verifies the underlying H2 score identities and a qualitative uniform gap
bound. [Exact checker](IsoclinicGlobalClassical.py) · [Lean gap theorem](IsoclinicGlobal.lean)

## The only region to test

Use the reference \(e\), the thirteen contacts \(S\), and the matching
coordinates of the [gap bound](IsoclinicGlobal.md). For the real scores
\(h_\sigma=\Re v_\sigma\) let \(M=\max_\sigma h_\sigma\) and
\(g_\sigma=M-h_\sigma\). The fourteen-term replacement preserves every
block expectation, including those of \(h\) and \(g\). At this rotation
its coefficient at \(1234\) is \(-79/2401\). The coefficients at the three
double transpositions, four selected three-cycles and six four-cycles in
\(S\) are \(368/2401,\ 128/2401,\ 144/2401\) respectively.

A strict violation therefore requires \(g_{1234}>0\). Multiply the scores
and gaps by \(2/g_{1234}\) and write
\[
g=e+\sum_{i=1}^{13}z_i R_i,\qquad
z_i\ge0,\qquad \sum_i w_i' z_i<158 ,
\]
where \(R_i\) are the coordinate directions that vary one of the thirteen
contact evaluations, and \(w_i'\) are the three groups of numerators above.
We use the entire closed simplex \(\sum_i w_i' z_i\le158\).

Let \(H\) be the matching Hessian, \(C(x)=x^T H(x)x\),
\(J=H(\mathbf 1)\), and \(K(x)=x^TJx\). Put \(q=\sum_{i=1}^7 z_i\) and
\(f=\sum_{i=8}^{13}z_i\). The exact quadratic coefficients give
\[
K(g)\ge \tfrac12(2-q)^2+f(2-3q).
\]
For \(q\le2/3\) the right side is at least \(8/9\). For \(q\ge2/3\),
use \(128q+144f\le158\) to lower-bound it by
\[
\tfrac{19}6\left(q-\tfrac{509}{456}\right)^2+\tfrac{16343}{65664}.
\]
Thus \(K>0\) on the entire simplex.

## A homogeneous degree-nine polynomial

The matching cubic satisfies
\(C(M\mathbf 1-g)=3M K(g)-C(g)\). For any \(g\) with \(K(g)\ne0\), write
\[
x(g)=\frac{C(g)}{3K(g)}\mathbf 1-g.
\]
Then \(C(x(g))=0\). For a spectral gap array this \(x(g)\) is precisely the
vector of real scores, since that vector satisfies the cubic.

The coefficient of degree four in \(M\) in
\(\det H(M\mathbf 1-g)\) vanishes. Indeed \(J\) has rank four and annihilates
\(\mathbf1\). On its ten-dimensional kernel, the symmetric form \(H(g)\)
has \(\mathbf1\) in the kernel of its compression, since
\(H(g)\mathbf1=Jg\). In a basis starting with \(\ker J\), the determinant
coefficient of \(M^4\) contains the determinant of that singular
compression. The rank-four update gives no coefficients of higher degree.
It follows that \(K(g)^2\det H(x(g))\) has at most a simple pole on \(K=0\).

Proposition 3.19 of Howard–Millson–Snowden–Vakil gives that the Hessian
determinant on the skew cubic is a square up to a nonzero scalar. Their
matching construction in Remark 3.2 is the signed sum of the 105 matching
cubes used here. Thus \(-K(g)^2\det H(x(g))\) is a square in the complex
rational function field. The quadratic polynomial \(K\) has rank four and
is irreducible over \(\mathbb C\), since a product of two linear forms
has rank at most two. A square has even order along this irreducible
polynomial, so the possible simple pole is removable. Its square root
is therefore a polynomial \(Q\), homogeneous of degree nine. At \(e\),
\(K(e)=2\) and \(\det H(x(e))=-4\), which fixes the sign \(Q(e)=4\).
Conjugating the square identity then shows \(Q\) has real coefficients.
[Proposition 3.19 and Remark 3.2](https://doi.org/10.1112/plms/pds016)

## Exact interpolation and positivity

The grid uses the integer vectors \(G_n=300e+2\sum_i n_iR_i\),
where \(n\in\mathbb N^{13}\) and \(\lvert n\rvert\le9\). For the normalized
vectors \(G_n/300\), the sum of the thirteen gaps is at most \(9/150<1/16\).
On each segment from \(e\) to one of these vectors, the quantitative
Hessian bound gives \(K>0\) and \(\det H(x(g))\ne0\). Accordingly the
positive square root at every grid point agrees with \(Q(e)=4\).
For each grid vector the checker verifies the integer square and
computes
\[
Q(G_n)=
 \frac{\sqrt{-\det\big(C(G_n)J-3K(G_n)H(G_n)\big)}}
 {3^7 K(G_n)^6}.
\]
The twelve simultaneous row and column symmetries preserving \(e\) reduce
the number of determinant evaluations. The checker verifies the
coordinate actions and Hessian congruences on a basis.

The products \(\prod_i\binom{n_i}{a_i}\) for \(\lvert a\rvert\le9\) form a
basis of the polynomials of total degree at most nine. Their evaluation
matrix on the grid is triangular with diagonal one when ordered by total
degree. Thus the exact forward differences determine the unique \(Q\)
on the normalization \(g_{1234}=2\).

On the simplex set \(u_i=w_i' z_i/158\) and \(u_0=1-\sum_i u_i\).
If \(\sum_\mu c_\mu u^\mu\) is \(Q(g)\) in ordinary powers of
\(u_1,\ldots,u_{13}\), its degree-nine Bernstein coefficient indexed by
\(\gamma\) with \(\lvert\gamma\rvert\le9\) is
\[
\sum_{\mu\le\gamma} c_\mu
 \frac{(9-\lvert\mu\rvert)!\,\prod_i\mu_i!\binom{\gamma_i}{\mu_i}}{9!}.
\]
This follows by homogenizing each monomial with
\((\sum_{i=0}^{13}u_i)^{9-\lvert\mu\rvert}\). The checker performs the
three basis changes by integer arithmetic with common positive
denominators. Every one of the \(497{,}420\) coefficients is positive,
and the exact minimum is
\[
\frac{122768660262059343}{2305843009213693952}.
\]
The Bernstein basis is nonnegative on the simplex and sums to one.
Consequently \(Q(g)>0\) everywhere in the candidate region.

For a spectral score the matching Hessian is singular, by the
conjugate-secant identity checked in the gap argument. This contradicts
\(K(g)>0\) and \(Q(g)>0\) in the candidate region. Therefore the signed
expected height is bounded by \(M\) for every rank-at-most-two \(Z\).
Complex support directions are absorbed by scaling a row of \(Z\).
The convex-hull containment follows by real separation in the plane.

The strict common-law obstruction follows from
\(\sum_\sigma w_\sigma e(\sigma)=-158/2401\) and \(e(\sigma)\ge0\).
The replacement coefficients depend continuously on the unitary. After
rescaling each candidate simplex to the same unit simplex, the strict
positive bounds for \(K\) and \(Q\) persist by compactness. This extends
both the support result and the obstruction to an open neighborhood in \(U(4)\).

The same polynomial proves the support bound throughout the normalized
family \(L(a,b,b,b)\). [Family proof](IsoclinicGlobalFamily.md)

```sh
python -E -s -B -OO IsoclinicGlobalClassical.py
```
