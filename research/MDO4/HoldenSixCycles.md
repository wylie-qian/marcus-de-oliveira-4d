# Six four-cycle axes cannot support a spectral gap

The class with all six four-cycle coefficients positive and the
other seven contact coefficients zero cannot arise from a complex
rank-at-most-two score. This rules out that seven-maximizer class
for every four-dimensional unitary. The pure five-cycle exclusion
covers the faces with fewer positive coefficients. [Gap coordinates](SevenContacts.md) · [Five-cycle proof](HoldenFiveCycles.md)

Normalize the positive exceptional coefficient to one and write
\(g=e_++aF_1+bF_2+cF_3+dF_4+eF_5+fF_6\). The \(F_i\) here denote
the ordinary pair indicators at \(3142,2413,4312,3421,2341,4123\).
Let \(x=(a,b,c,d,e,f)>0\). Use the matching Hessian \(H\),
the cubic \(C(g)=g^TH(g)g\), and the quadratic \(K(g)=g^TJg\),
where \(J=H(\mathbf1)\). [Matching polynomial](IsoclinicGlobalClassical.md)

## The positive zero locus

Set \(k=K(g)/2\), \(P=C(g)/6\), and let \(E_5,E_6\) be the elementary
symmetric polynomials of degrees five and six in \(x\). The polynomial
\(k\) is one plus all linear terms and all pair products across
the three sets \(\{a,b\},\{c,d\},\{e,f\}\). The polynomial \(P\) is
one plus all linear terms, all pair products, all triple products
containing one of those three pairs, and
\(T=ace+adf+bcf+bde\). The exact restriction of the matching
polynomial is
\[
Q(g)=4\big[P^2-4PE_5-4E_6(4P-k)\big].
\]
The checker verifies these identities on the degree-nine interpolation
grid in the positive reference component. In particular \(0<k\le P\).
[Exact checker](HoldenSixCycles.py)

The positive zero locus of \(Q\) is path connected. On each ray
\(x=tv\) with \(v>0\),
\[
\frac{Q(g)}{4P^2}
=1-4\left(\frac{E_5}{P}+\frac{E_6}{P}(4-k/P)\right).
\]
The first term in parentheses strictly increases because
\(tP'/P\le3\). For the second term, \(t(k/P)'\le2k/P\) and
\(k/P\le1\). Its derivative multiplied by \(tP/E_6\) is
\((6-tP'/P)(4-k/P)-t(k/P)'\ge7\).
The sum in parentheses increases from zero to infinity. Each
positive ray therefore contains a unique root, continuous in the
ray direction by its strictly nonzero derivative. The directions
with coordinate sum one form a convex set.

## The height coefficients

At a root write \(m=P/k\) and \(h=m\mathbf1-g\). The cubic and
matching polynomial identities give \(C(h)=\det H(h)=0\).
The rank bound on the entire algebraic secant locus gives
\(\operatorname{rank}H(h)\le12\), including at nongeneric roots.
[Secant rank argument](HoldenFiveCycles.md) · [Howard–Millson–Snowden–Vakil, Proposition 3.19](https://doi.org/10.1112/plms/pds016)

The determinant \(\det H(u\mathbf1-g)\) has degree at most three in
\(u\). As in the five-cycle calculation, \(J\) has rank four and
the compression of \(H(g)\) to \(\ker J\) annihilates \(\mathbf1\).
Denote the constant and cubic coefficients by \(A_0,A_3\), and set
\[
D=\frac{A_0}{4E_6},\qquad S=\frac{A_3}{4k},\qquad
\delta=(a-b)(c-d)(e-f).
\]
These are polynomial quotients. For \(D\), the checker verifies an
affine kernel vector of \(H(g)\) at \(f=0\). The symmetries give
all six linear factors of \(A_0\), so \(D\) has degree at most eight.
For \(S\), choose a unimodular basis of the fourteen-dimensional
space whose first nine vectors span a complement of \(\mathbf1\)
in \(\ker J\), followed by \(\mathbf1\) and four vectors complementary
to \(\ker J\). Let \(B\) be the nine-by-nine compression of \(H(g)\)
and \(J_4\) the last four-by-four block of \(J\).

In this basis the row of \(H(g)\) indexed by \(\mathbf1\) is zero
in the first ten columns, and its last four entries form
\(v^T=(J_4 g_4)^T\), by \(H(g)\mathbf1=Jg\). In the determinant
coefficient of \(u^3\), three of the last four rows and columns
are supplied by \(J_4\). The remaining row and column pair with
\(\mathbf1\). Their signed cofactor sum is
\(-v^T\operatorname{adj}(J_4)v\), multiplied by \(\det(-B)\).
Here \(\det J_4=1\) and \(v^T J_4^{-1}v=K(g)\), so
\(A_3=K(g)\det B\) and \(S=\det B/2\) has degree at most nine.

Interpolating these two quotients gives the identities and
coefficient bounds
\[
kD+4PS=4(P-1)\frac{Q(g)}4+4P\delta(4E_5+16E_6-P),
\qquad
D-4PT\ \text{has nonnegative coefficients and constant term }4.
\]
The grids for \(D\) and \(S\) have total degrees eight and nine,
respectively. The one for \(D\) is shifted by one in each
coordinate to keep its divisor positive. [Exact checker](HoldenSixCycles.py)

## Excluding the real spectral scores

On \(Q=0\) we have \(P=4E_5+4E_6(4-k/P)>12E_6\) and
\(P(4E_5+16E_6-P)=4kE_6\). The coefficient identity simplifies to
\[
A_3=-\frac{k^2}{P}(D-16E_6\delta),\qquad A_0=4E_6D .
\]
The expansion of \(\delta\) gives \(\delta\le T\). Consequently
\(D\ge4P\delta\), and \(D-16E_6\delta>2D/3>0\).
The polynomial in \(u\) has a double root at \(m\) by the rank
bound. Its third root \(u_0\) satisfies
\[
\frac{u_0}{m}
=\frac{4kE_6D}{P^2(D-16E_6\delta)}
<\frac12 ,
\]
using \(k\le P\) and \(P>12E_6\). Thus the coefficient of \(t^2\)
in \(\det H(h+t\mathbf1)=A_3t^2(m+t-u_0)\) is strictly negative.

As in the five-cycle proof, the nonzero coefficient of \(t^2\)
forces a two-dimensional Hessian kernel and makes the restriction
of \(J\) to it nondegenerate. Its inertia is locally constant, so
it is constant on the connected locus. At \(x=(1,1,1,1,1,1)\),
the free-coordinate kernel basis gives the matrix
\(\left(\begin{smallmatrix}-2&-1\\-1&-2\end{smallmatrix}\right)\).
The restriction is therefore negative definite at every root.

If \(h\) were the real part of a complex matching score with
imaginary part \(y\), the matching quadrics would give
\(H(h)y=0\) and \(H(y)y=H(h)h\). Contracting the second identity
with \(\mathbf1\) gives \(K(y)=K(h)=K(g)=2k>0\), contradicting
the negative restriction. This excludes the entire positive zero
locus and hence the pure six-cycle gap. [Matching quadrics](SpectralMatching.lean)

~~~sh
python -E -s -B -OO HoldenSixCycles.py
~~~
