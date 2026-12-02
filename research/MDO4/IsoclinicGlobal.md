# Spectrum-uniform support at an obstructed orthogonal matrix

Take \(U_*=L(4609,7760,7760,7760)/14209\), where \(L\) is left quaternion
multiplication with the signs in [Isoclinic.lean](Isoclinic.lean). For every complex
matrix \(Z\) of rank at most two, write
\(v_\sigma=\prod_{i=0}^3 Z_{i,\sigma i}\). The real Leibniz weights of \(U_*\)
give \(\sum_\sigma w_\sigma v_\sigma\in\operatorname{conv}\{v_\sigma\}\).
The same holds throughout an open neighborhood of \(U_*\) in the complex
unitary group. Every matrix in a sufficiently small such neighborhood has a
strict obstruction to spectrum-independent convex weights on the block
marginals. This applies in particular to the lifted H2 support inequality
for every spectrum and ordered triple.

The arithmetic below is verified by
[IsoclinicGlobal.py](IsoclinicGlobal.py). The verifier uses integer and
rational arithmetic and does not require numerical optimization.
The Lean theorem `exists_contact_gap_bound` verifies a uniform positive
gap constant for the H2 scores, using the same fourteen coordinates as
`SpectralMatching.real_score_constraints`. The explicit constant \(1/32\),
the stated matrix and its open neighborhood use the quantitative argument
and exact arithmetic below. [Lean proof](IsoclinicGlobal.lean)

## A uniform inequality on the thirteen gaps

Write \(h_\sigma=\Re v_\sigma\), \(M=\max_\sigma h_\sigma\), and
\(g_\sigma=M-h_\sigma\). Define \(S\), in one-based notation, by

\[
S=\{2143,3412,4321,\ 1423,3241,4132,2314,\ 3142,2413,4312,3421,2341,4123\}.
\]

For every rank-two input as above,

\[
\sum_{\sigma\in S}g_\sigma\ \ge\ \frac{g_{1234}}{32}.
\tag{1}
\]

If \(g_{1234}>0\), multiply the scores by \(2/g_{1234}\) and work with
\(g_{1234}=2\). For every permutation use the following point of the space
of block functions as a reference gap:

\[
e(\sigma)=\frac12\left(\#\{i:\sigma i=i\}+
\mathbf1_{\sigma\{0,1\}\in\{\{0,2\},\{1,3\}\}}-
\mathbf1_{\sigma\{0,2\}\in\{\{0,1\},\{2,3\}\}}\right).
\]

It has value two at the identity, zero on \(S\) and one elsewhere.

### Cubic and Hessian

Factor \(Z\) into row and column vectors in \(\mathbb C^2\), using the
antisymmetric bracket as their pairing. Introduce eight vectors
\(u_0,\ldots,u_7\), with \(Z_{ij}=[u_i,u_{4+j}]\).
For each matching \(m\) of the eight labels let \(r_m\) be the product of
its four brackets, each ordered with the smaller label first. Let
\(\epsilon_m\) be the parity of the concatenation of the pairs in \(m\).
The 24 bipartite matchings give the original products \(v_\sigma\).

All 105 bracket products are linear combinations of fourteen bipartite
products, with coefficients denoted by the row vectors \(\ell_m\).
The verifier checks this expansion in the 70 possible bracket monomials.
Use those fourteen products as coordinates and write

\[
C(z)=\sum_m\epsilon_m(\ell_m z)^3,\qquad
H(z)=\sum_m\epsilon_m(\ell_m z)\ell_m^T\ell_m .
\]

This is the matching form of the skew cubic of Howard, Millson, Snowden
and Vakil. For the vector \(v\) of bracket products the polynomial
identity \(H(v)v=0\) is verified by expanding squared brackets in each
coordinate. The symmetric trilinear form defining \(C\) thus vanishes
when two arguments are \(v\), and also when two are \(\bar v\).
Consequently \(C(h)=0\) for \(h=\Re v\), and \(H(h)(v-\bar v)=0\).
If \(v=\bar v\ne0\), use \(H(v)v=0\) instead. If \(v=0\), then \(H(h)=0\).
In every case \(H(h)\) is singular.

The constant vector \(\mathbf1\) has matching value one on bipartite
matchings and zero on the rest. The alternating sum over the bipartite
products vanishes throughout their fourteen-dimensional space. For
\(K(g)=\sum_\sigma\operatorname{sgn}(\sigma)g_\sigma^2\), expanding the
cubic along the constant vector gives

\[
C(M\mathbf1-g)=3M K(g)-C(g).
\]

Here \(h,g,e,\mathbf1\) can be identified with their fourteen
coordinates. When \(K(g)\ne0\), the condition \(C(h)=0\) gives
\(M-1=-C(\mathbf1-g)/(3K(g))\).

### Quantitative separation

The fourteen evaluations at the identity and \(S\) are independent in
the bracket-coordinate space. With \(z_\sigma=g_\sigma\ge0\) for
\(\sigma\in S\), write \(g=e+\sum_{\sigma\in S}z_\sigma R_\sigma\) using
their coordinate directions. Set \(s=\sum z_\sigma\) and
\(H_0=H(\mathbf1-e)\). Exact calculations give

\[
\begin{aligned}
K(g)&\ge 2-2s-\tfrac32s^2,\\
|C(\mathbf1-g)|&\le 3s+3s^2+\tfrac32s^3,\\
\|H_0^{-1}H(\mathbf1)\|_\infty&\le8,\\
\max_{\sigma\in S}\|H_0^{-1}H(R_\sigma)\|_\infty&\le\tfrac{21}{2}.
\end{aligned}
\]

The inverse and the row-sum norms are computed over the rationals. The
polynomial bounds follow by bounding each homogeneous coefficient in
the ordered expansion over the \(z_\sigma\). If \(s\le1/16\), the lower
bound for \(K(g)\) is positive and the displayed estimates give

\[
\|H_0^{-1}(H(h)-H_0)\|_\infty
\le 8|M-1|+\tfrac{21}{2}s<1.
\]

The last strict inequality is checked at \(s=1/16\), where the numerator
bound increases and the denominator bound decreases with \(s\).
This implies that \(H(h)\) has zero kernel, contradicting its
singularity. Thus \(s>1/16\) at the chosen normalization, proving (1).

## The matrix and its neighborhood

Holden's fourteen-term signed replacement preserves all block masses
and is supported on the identity and \(S\). For an explicit finite
verification, its coefficients are linear in the input weight array.
The checker verifies preservation of every equicardinal block on each
of the 24 permutation basis arrays. The height \(h\) is a block
function since it is the real part of a product of rank-two pairings.
Indeed, expanding one factorization \(Z_{ij}=a_i b_j+c_i d_j\) groups
the terms by the image of the row subset that selects \(a_i b_j\).
The replacement therefore preserves the weighted height and the weighted
gap.

Write the replacement coefficient at the identity as \(-\tau\).
Any matrix for which \(\tau>0\) and each replacement coefficient on
\(S\) is at least \(32\tau\) satisfies

\[
\sum_\sigma w_\sigma g_\sigma
\ge-\tau g_{1234}+32\tau\sum_{\sigma\in S}g_\sigma\ge0
\]

by (1). At \(U_*\), write the replacement weights with common
denominator \(14209^4\). The identity coefficient is
\(-18620167671039\), and the least numerator on \(S\) is
\(597888567097600>32\cdot18620167671039\). These inequalities are
strict and the block masses depend continuously on the unitary matrix.
They give the claimed open neighborhood in the unitary group.
Throughout it, the exceptional block function \(e\) has signed mean
\(-2\tau\), while \(e\ge0\) at every permutation. This separates each
matrix's block masses from the convex hull of permutation block masses.

For the family \(L(a,b,b,b)\) with \(a^2+3b^2=1\), the checker also verifies
the coefficient of each monomial of the replacement. After dividing by
\(b^4\) for \(b>0\), and writing \(x=a/b\), the obstruction is
\(t=x(2-3x-x^3)\). The coefficients on the three groups in \(S\) are
\(1-x^2+2x\), \(2x\), and \((1-x)^2\), respectively. Thus the same
support conclusion follows throughout the interval
\[
 \tfrac12 < x < r,\qquad 32x^4+97x^2-66x+1\ge0,
 \qquad r^3+3r=2,\quad r>0.
\]
At the classical rotation \(a=1/7,\ b=4/7\), the obstruction and the three
coefficient groups are \(79,368,128,144\) in units of \(1/2401\).
The degree-nine Bernstein proof covers these coefficients for arbitrary
complex spectra. [Classical rotation](IsoclinicGlobalClassical.md)

The rank-two formulation follows for the usual determinant vertices by
taking \(Z_{ij}=a_i+b_j\). For H2, factor the real functional as
\(\Re(\alpha P+\beta Q)\) and take the row factors
\(c\), \(1+c\), \(\alpha+\beta c\), and \(1\), placed in the retained
and remaining rows. Arbitrary complex support directions are absorbed
by scaling one row of \(Z\). The separation theorem in the complex plane
then gives convex-hull containment.

Sources for the matching cubic and the signed replacement are
[Howard–Millson–Snowden–Vakil](https://doi.org/10.1112/plms/pds016) and
[Holden](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/holden-mi05-2026-09-13/report.tex).
