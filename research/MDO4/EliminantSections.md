# Direct polynomial check of all 276 canonical sections

For every canonical support on at most six ordinary axes, the integral
eliminant is \(-27Q^2\), coefficient by coefficient. Here \(Q\) is
the signed polynomial used in the sign and Hessian classification,
normalized by \(Q(e)=4\). This gives a second derivation of every
section used in the four-dimensional written argument. It needs the
degree-three height bound and the eliminant formula proved in Lean.
[Height bound](SpectralHeight.lean) · [Integral eliminant](SpectralEliminant.lean) · [All rank-two gaps](SpectralEliminantContinuity.lean) · [Finite classification](ContactBudgets.md)

For fixed axes \(I\), take \(g=e+\sum_{i\in I}x_iT_i\) over
\(\mathbb Z[x_i:i\in I]\). Write

\[
 k=K(g)/2,\qquad p=C(g)/6,\qquad
 D(m)=\det(mJ-H(g))=d_0+d_1m+d_2m^2+d_3m^3 .
\]

Four polynomial determinants, at \(m=0,1,-1,2\), determine the four
coefficients. Fraction-free elimination with row exchanges computes
the determinants. Every polynomial division checks its remainder.
In particular \(d_3/k\) is computed as an integer polynomial before
using it in

\[
 F=-\tfrac14\left(k^2d_0+kp d_1+p^2d_2+p^3(d_3/k)\right).
\]

The integral eliminant equals \(-432F\). The checker squares the
proposed integer root \(q\), verifies \(q^2=F\), orients it by
\(q(0)=1\), and checks its total degree is at most nine. The square
identity is therefore valid at points where \(k=0\). In comparison
mode the checker reconstructs the earlier simplex interpolation and
compares every coefficient of \(4q\) with the positively normalized
classification polynomial.

| Active axes | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Verified sections | 1 | 3 | 9 | 25 | 51 | 81 | 106 |

Using Python with `python-flint==0.9.0`, run from the repository root:

```sh
python -B -OO research/MDO4/EliminantSections.py --compare-table
```

Both computations agree on all 276 representatives. The SHA-256 of
their oriented, sorted coefficient lists is
`1501f220efc17b2e1b5720acd596f22f7db01b6572f3187364e75af352ec002e`.
The 276-way comparison runs in exact computer algebra. The Lean
module for the entire 2413 axis separately checks its square
identity in the kernel. [Direct checker](EliminantSections.py) · [Single-axis Lean identity](MatchingDetCertificate.lean)

## Three-axis coefficient tables

The sixteen residual three-axis representatives have an integral factor normalized to constant term one. The generator enumerates the physical orbit representatives, removes the supports already contained in a crossed-block translate, computes the polynomial determinant and emits its signed coefficients in lexicographic exponent order. To reproduce the Lean table, run the following from the repository root and compare the output with the checked-in data. [TripleSectionData.lean](TripleSectionData.lean) · [Sparse evaluation and coefficient bounds](SectionPolynomial.lean)

```sh
python research/MDO4/EliminantSections.py --write-lean-triples triples.lean
git diff --no-index research/MDO4/TripleSectionData.lean triples.lean
```
