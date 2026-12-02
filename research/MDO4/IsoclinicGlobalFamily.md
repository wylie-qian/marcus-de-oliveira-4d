# All spectra for \(L(a,b,b,b)\)

For every \(a,b\in\mathbb R\) with \(a^2+3b^2=1\), the quaternion rotation
\(U=L(a,b,b,b)\) satisfies the support bound for every complex
\(4\times4\) matrix \(Z\) of rank at most two. Its signed expectation of
\(\prod_i Z_{i,\sigma i}\) is in the convex hull of the permutation
products. This gives the determinant containment and every ordered H2
support inequality for this family.

The proof uses the degree-nine polynomial \(Q\) from the [classical
rotation](IsoclinicGlobalClassical.md) and a finite integer and rational
arithmetic check. The small-parameter calculation covers the limit as
\(a/b\) tends to zero using a product of two Bernstein bases. [Exact checker](IsoclinicGlobalFamily.py)

## Parameter range and replacement weights

Changing the overall sign of this order-four rotation preserves the
Leibniz weights. Transposing it inverts the permutation labels and can be
absorbed by transposing \(Z\). Thus it suffices to take \(a,b\ge0\).
For \(b=0\) the weights are those of the identity permutation. For \(b>0\)
write \(x=a/b\).

Let \(r>0\) solve \(r^3+3r=2\). The finite extreme-ray list of pointwise
nonnegative block functions contains 16 singleton indicators, 18 pair
indicators and 48 exceptional rays. The indicator expectations are
nonnegative by the block minor formula. The expectation of each
exceptional ray, divided by \(b^4\), is a polynomial in \(x\).
The only such polynomial that can be negative for \(x\ge0\) is
\[
2x(x^3+3x-2),
\]
for the reference ray \(e\). The checker confirms all other signs by
coefficient signs or by completing a quadratic square. Consequently
\(x=0\) and \(x\ge r\) have a common convex permutation law and satisfy
the bound. [Extreme-ray enumeration](BlockCone.py)

For \(0<x<r<1\), put \(\phi=2-3x-x^3>0\) and \(\tau=x\phi\). In units of
\(b^4\), the fourteen-term replacement has coefficient \(-\tau\) at the
identity. Its three groups of positive coefficients are
\[
p_D=1-x^2+2x,\qquad p_P=2x,\qquad p_F=(1-x)^2 .
\]
Here \(D\) denotes the three double transpositions, \(P\) the four
selected three-cycles, and \(F\) the six four-cycles. The replacement
and its coefficients were checked by homogeneous monomial expansion.
[Replacement identity](IsoclinicGlobal.md)

A strict violation needs \(g_{1234}>0\). After scaling to
\(g_{1234}=2\), write \(g=e+\sum_i z_iR_i\) as in the classical proof.
The contact gaps lie in the simplex
\[
z_i\ge0,\qquad \sum_i z_i/\lambda_i<1,\qquad
(\lambda_D,\lambda_P,\lambda_F)
  =\left(\frac{2x\phi}{1+2x-x^2},\ \phi,\ \frac{2x\phi}{(1-x)^2}\right).
\]
Each group uses the indicated radius.

## Three covering simplexes

These radii obey
\[
\lambda_D\le\min(4x,1/2),\quad
\lambda_P\le2-3x,\quad
\lambda_F\le\min(9x/2,2).
\]
For the bound \(\lambda_D\le1/2\), the difference after clearing the
denominator is \(1-6x+11x^2+4x^4>0\). For \(\lambda_F\le2\) it is
\(x^4+(2x-1)^2\), and for \(\lambda_F\le9x/2\) it is
\((1-3x)^2+4x^3\). Thus the following outer simplexes cover the possible
violating gaps.

| Range of \(x\) | Double-transposition radius | Three-cycle radius | Four-cycle radius |
|---|---:|---:|---:|
| \(0<x\le1/8\), \(t=8x\) | \(t/2\) | \(2-3t/16\) | \(9t/16\) |
| \(1/8\le x\le1/4\) | \(1/2\) | \(13/8\) | \(9/8\) |
| \(1/4\le x<r\) | \(1/2\) | \(79/64\) | \(2\) |

In the last row one uses monotonicity of \(\phi\) and
\(\phi(1/4)=79/64\). In each simplex let \(d,p,f\) be the sums of the
gaps in the three groups. The quadratic \(K(g)=g^TH(\mathbf1)g\) obeys
\[
K(g)\ge \tfrac12(2-d-p)^2+f(2-3d-p).
\]
Compared with the classical bound, each three-cycle and four-cycle
cross coefficient \(R_i^TH(\mathbf1)R_j\) is at least \(-1/2\).
The other coefficient bounds are unchanged. Since \(4d+p+f\le2\) on all
three covering simplexes, the second term is nonnegative. The first
term is positive because \(d+p=2\) would force \(d=f=0\) and \(p=2\),
while every three-cycle radius in the table is strictly less than two
at \(x>0\).

## Certified positivity of the degree-nine polynomial

Reuse the unique degree-nine interpolation of \(Q\) from the classical
proof, with \(Q(e)=4\). The two fixed simplexes each give \(497{,}420\)
strictly positive Bernstein coefficients.

For the first row use barycentric variables \(u_0,\ldots,u_{13}\) and
write \(z_i=\lambda_i(t)u_i\). The polynomial in \(t\) and the \(u_i\)
has degree at most nine in \(t\) and total degree at most nine in the
barycentric variables. For an ordinary monomial with total powers
\(d',p',f'\) in the three groups, the radius contribution is
\[
\frac{(8t)^{d'}(32-3t)^{p'}(9t)^{f'}}{16^{d'+p'+f'}} .
\]
The checker expands this univariate factor and transforms its
coefficients to the degree-nine Bernstein basis on \([0,1]\). It
applies the multivariate Bernstein transform to each resulting layer in
the thirteen contact variables. All \(4{,}974{,}200\) coefficients
are nonnegative. The coefficients of the layer multiplying \(t^9\)
are all strictly positive, so \(Q(g)>0\) throughout the first simplex
for each \(t>0\).

The real spectral scores are \(C(g)\mathbf1/(3K(g))-g\) and must have
singular matching Hessian. On all three covering simplexes the identity
\(Q(g)^2=-K(g)^2\det H(C(g)\mathbf1/(3K(g))-g)\), with \(Q,K>0\),
rules out singularity. The signed support bound follows for every
normalized quaternion in the stated family.

For each fixed \(0<x<r\), the actual radii are positive and the bounds
for \(K\) and \(Q\) are strict on the corresponding closed simplex.
Continuity after rescaling to a fixed unit simplex extends both the
support bound and the positive common-law obstruction to an open
neighborhood of that rotation in the unitary group.

```sh
python -E -s -B -OO IsoclinicGlobalFamily.py
```
