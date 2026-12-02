# Coefficient bound for two integer bases

For an integer polynomial \(p\), let \(\|p\|_1\) be the sum of the
absolute values of its coefficients. Multiplication is submultiplicative
for this norm. Expanding the determinant and bounding the sum over
permutations by the sum over all column choices gives
\[
 \|\det A\|_1 \le \prod_j \sum_i \|A_{ij}\|_1.
\]
Each fixed left and right factor in the certificate has determinant
one. Applying these factors to a matrix pencil preserves its
determinant and lowers its column sums.

Write \(g=e+\sum_a x_a T_a\), \(K=K(g)\), and \(C=C(g)\).
Summing the absolute values in the polarized expressions gives
\(\|K\|_1\le56\) and \(\|C\|_1\le516\). Put
\(D_m=\det H(m\mathbf1-g)\) and let \(W\) be the determinant of the
nine-dimensional compression. The exact checked bounds in order
\(D_0,D_1,D_{-1},D_2,W\) are
\[
(1208186648395776,\ 90476104384512000,\ 145975511051403264,\
 894191998913740800,\ 12138577920).
\]
The four height values recover the coefficients of the height
determinant, a polynomial of degree at most three. They give
\[
6E=162K^2D_0+9CK(6D_1-2D_{-1}-3D_0-D_2)
       +9C^2(D_1+D_{-1}-2D_0)+6C^3W .
\]
Applying the norm bound to this expression gives
\[
\|E\|_1\le 170602883727884078284800.
\]
Omitting directions restricts variables to zero and can only lower
the coefficient mass. The checker recomputes the Hessian pencils,
the normalized compression, the determinant of every change of
coordinates, all five products, and the signed factor table masses.
[Exact checker](CompactSectionBound.py) · [Integer changes](CompactSectionBoundData.json)

The Lean arithmetic reuses the left and right changes for height
\(-1\) at all four heights. This shares the kernel checks for the
thirteen direction matrices. The five products become
\[
(13549163972198400,\ 94613757162946560,\ 145975511051403264,\
 618220816238592000,\ 12138577920),
\]
giving the coefficient bound \(173876990605754435371008\). The same
two integer bases apply. [Lean bound and recovery](CompactSectionArithmetic.lean)

Together with \(\|q\|_1\le2^{16}\), the coefficient bound for
\(E+432q^2\) is strictly less than \(2^{78}\). In the degree box,
positional substitution preserves each coefficient in a separate
position. An integer polynomial vanishing at the two distinct
bases \(2^{38}\) and \(2^{40}\) has constant coefficient divisible
by their product. The strict coefficient bound makes that
coefficient zero. Removing one power of the positional variable and
repeating gives the same conclusion for every coefficient.
[Mixed degree box](CompactSectionMixedDegree.md) · [Integer root argument](KroneckerBases.lean)

Run the arithmetic checker from this directory.

```sh
python -E -s -B -OO CompactSectionBound.py
```
