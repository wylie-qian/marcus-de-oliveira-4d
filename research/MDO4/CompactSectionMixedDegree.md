# Degree four in each nonsingleton ordinary direction

Write \(H(x)\) for the matching Hessian, \(J=H(\mathbf 1)\), and
\(T(x,y,z)=x^{\mathsf T}H(y)z\) for its symmetric polarization.
Let \(u\) be an ordinary direction with \(J u\ne0\). These are the
three principal and six crossed directions. The direction matrices
have rank four and satisfy \(H(u)u=0\) and
\(T(u,\mathbf 1,u)=0\).

On \(g+t u\), put \(K=k_0+k_1t\), where
\(k_1=2T(g,\mathbf 1,u)\), and \(C=c_0+3q t\), where
\(q=T(g,u,g)\). Use \(D=3K\), \(S=C\mathbf 1-Dg\), and
\(B=H(u)\). Thus the cleared Hessian is
\(A=H(S)-tD B\). Its entries have degree at most two in \(t\).

Choose a fixed basis \(P\) whose last vector is \(u\) and in which
\(P^{\mathsf T} B P\) is supported in its first four rows and
columns. The principal four-by-four pivots for the direction
factorization also construct this basis over the integers. For each
unselected coordinate vector subtract its projection onto the
four pivot coordinates. This leaves ten integral kernel vectors with
the identity matrix on the unselected coordinates. Replace one of them
by \(u\), choosing a coordinate where \(u\) is one. The basis remains
unimodular. [Exact basis checks](CompactSectionMixedDegree.py)

Write \(s\) for the last coordinate of \(S\) in the \(P\) basis.
In \(P^{\mathsf T} A P\), replace the last column by
\(P^{\mathsf T}A(tD u+S-su)\). The determinant is multiplied by \(tD\),
as \(S-su\) is a combination of the other columns of \(P\).
By symmetry of \(T\) and \(Bu=0\), we have \(H(S)u=B S\).
The new column is \(P^{\mathsf T}H(S)(S-su)\), of degree at most two.
Its last entry is
\[
 S^{\mathsf T} B S
 = D(D q-C k_1)
 = D(3k_0 q-c_0 k_1).
\]
Here \(T(u,\mathbf 1,\mathbf 1)=0\) follows from \(J\mathbf 1=0\).
The last entry therefore has degree at most one. The rest of the
last row is supported in the first four positions, since it is
\((B S)^{\mathsf T}P\), and has degree at most one there.

In a nonzero determinant term of the updated matrix, the last row
uses the last column or one of the first four columns. The degree cap
in either case is \(18\), by adding \(2\) for the first four columns
and the last column, \(1\) for the other nine columns, and deducting
one for the chosen column in the last row.
When \(k_1\ne0\), \(tD\) has degree two, so \(\det A\) has degree at
most sixteen. The cleared determinant identity
\[
 27\det A = 3^{14} K^{12}E(g+tu)
\]
then bounds the \(t\)-degree of \(E(g+tu)\) by four. For \(k_1=0\),
first replace \(g\) by \(g+Yw\) in the polynomial coefficient ring
\(R[Y]\), where the constant vector \(w\) is chosen with
\(T(w,\mathbf 1,u)\ne0\). Such a standard coordinate vector exists
because \(Ju\ne0\). The proved bound over \(R[Y]\) survives setting
\(Y=0\).

The existing bound of six remains available for singleton directions.
This yields mixed radix five for every principal or crossed direction,
and seven for every singleton direction. The factor tables use degrees
at most two or three in those variables respectively. The validation
of a complete section by mixed-radix arithmetic also needs a certified
coefficient bound and equality at sufficiently many bases.

Run `python -E -s -B CompactSectionMixedDegree.py` from this directory
to check the integral coordinate changes, all thirteen axis identities,
and the degree boxes for all 57,691 signed coefficients. The largest
positional stride in the original order is 16,807 with uniform radix
seven. The mixed box yields the following distribution over the 103 rows.

| Largest stride | Rows |
|---:|---:|
| 3,125 | 10 |
| 4,375 | 26 |
| 6,125 | 42 |
| 8,575 | 20 |
| 12,005 | 5 |

Lean proves the bound for an arbitrary univariate slice, including
the specialization where the height quadratic has zero slope.
The multivariate theorem `CompactSectionDegreeOf.eliminant_degreeOf`
isolates each coordinate in turn. [Lean degree proof](CompactSectionDegrees.lean)

The original uniform-radix check and the full mixed-radix integer
benchmark are measured separately. [Benchmark and reproduction](CompactSection.md)
