# Reducing shared-assignment facets to more contacts

Suppose a lifted support direction has exactly four maximizing permutations
and at least three assign the same row to the same column. Its support
inequality follows from the inequalities with at least five maximizing
permutations. The reduction uses one variable spectral point, permits an
arbitrary genuine unitary, and returns to finite nodes in the normalized
lift after relabeling. The four-contact chain of facet 53 is in this class.

## Changing the projective coordinate chart

Represent the 24 complex vertices before real projection as
\(Z_\sigma=\prod_i[A_i,B_{\sigma(i)}]\), where the brackets are determinants
of nonzero homogeneous representatives in \(\mathbb C^2\). Write \(A,B\) for
the corresponding sets of projective points. Applying a common invertible
linear map to all representatives multiplies every matching product by the
fourth power of its determinant. Changing any of the eight representatives
also introduces a common nonzero complex factor. These factors can be
absorbed into the real functional. Exchanging \(A,B\) inverts permutation
labels and transposes the unitary, preserving the signed expectation.

A repeated point on either side gives the repeated-node case. To see this
projectively, transpose first if needed so that the repeats are on the
column side. Approximate the row roots by distinct roots avoiding the
columns, take three of them to \(0,-1,\infty\), and apply the finite
repeated-node result. The unnormalized matching products and their real
support inequality are continuous in the representatives. If all eight
points lie on one generalized circle, make them finite and real by a
projective change of chart. The signed expectation is then the determinant
of the difference of two Hermitian matrices by the Leibniz identity.
Fiedler's determinant bounds give both scalar extrema.
[Repeated.lean](Repeated.lean) · [Fiedler](https://doi.org/10.1090/S0002-9939-1971-0286814-1)

Assume both sets have four distinct points. The starting normalized lift
makes \(A\ne B\), since an anchor is at infinity and the columns are finite.
Let \((i,j)\) be a shared assignment among three of the contacts. Put
\(A'=A\setminus\{A_i\}\), \(B'=B\setminus\{B_j\}\). If \(B'\subset A\) and
\(A'\subset B\), then \(A'=B'=A\cap B\). Only the two derangements of these
three common points can have nonzero product among the six permutations
with the shared assignment. Thus one of the three contacts has zero
product, and all six have the maximizing score zero. This contradicts the
four-contact hypothesis.

We can choose a side so that its three fixed points include a point outside
the opposite side and their generalized circle omits some point of the
opposite side. If \(B'\not\subset A\) and \(A'\not\subset B\), and neither
circle omits a point on the opposite side, the circles through \(A'\) and
\(B'\) coincide and contain all eight points. If \(B'\subset A\) and
\(A'\not\subset B\), then \(A_i\in B\). Containment of \(B\) in the circle
through \(A'\) again puts all eight points on one circle. Hence moving
\(A_i\) works in this case. The other one-sided case follows by exchanging
the roles. After transposing if necessary, write \(B_j\) for the point being
moved and take one opposite root outside the fixed circle to infinity.
The three fixed columns then have distinct noncollinear finite coordinates.

## Linear movement to an additional contact

Send two more row roots to \(0,-1\). The four row factors evaluated on the
moving column point \((X,Y)\) have the form
\[
X,\qquad X+Y,\qquad \alpha Y+\beta X,\qquad Y,
\qquad \alpha\ne0,\quad\alpha\ne\beta,\quad\beta\ne0.
\]
The real functional's complex multiplier can be included in the third
factor. Each real projected vertex is now a linear functional of
\((X,Y)\in\mathbb C^2\), viewed as a real space of dimension four. Fix one
old contact in the shared group as the reference. Write \(g_\sigma\) for
its score minus that of \(\sigma\), so all gaps are linear in \((X,Y)\).

The gap map is injective. If all scores for a vector \((X,Y)\) agree, fix
the moving column in row 0 and compare assignments of the remaining
columns that differ by exchanging rows 1 and 2. Their score differences
are real parts of \(X(\alpha-\beta)(c_u-c_v)\). Two independent real
directions \(c_u-c_v\) force \(X=0\). Fixing the moving column in row 1 and
exchanging rows 0 and 2 yields real parts of
\((X+Y)\alpha(c_u-c_v)\), forcing \(X+Y=0\).

The gaps within the shared group have the form \(\Re(d_\sigma L(X,Y))\)
with a common complex linear factor \(L\). It is nonzero at the starting
point, since its vanishing would put all six permutations of this group
among the contacts. The factors \(d_\sigma L\) for the tied group all have
zero real part there. Consequently their real linear equations are
proportional, and one real equation preserves the ties within the group.
At most one other contact supplies a second equation.

Choose a nonzero real direction satisfying these two equations and
\(\sum_\sigma g_\sigma(v)=0\). This is possible by dimension four. The gap
map is injective, so its nonzero image on this direction has coordinates
of both signs. Use the sign of the direction for which the signed gap
\(\sum_\sigma w_\sigma(U)g_\sigma\) does not increase. Move up to the first
time one of the strictly positive gaps reaches zero. All previous ties
and all other nonnegative gaps are preserved. This gives an extra contact
and an at-most-equal signed gap.

The new homogeneous point is nonzero because the positive sum of gaps
stays fixed during the movement. The permanent unmatched point among the
three fixed columns ensures the two sets remain unequal. For a distinct
column set, choose a row root outside it, send that root to infinity, and
send two other row roots to \(0,-1\). This returns to the normalized lift
with all four columns finite, including when the moved point had
\(Y=0\) in the previous chart. A new repeated column belongs to the known
repeated-node case.

## Contact planes with maximum score zero

When the maximum real score is zero, it also suffices that one column is
assigned to at most two different rows among the four contacts. The transpose
gives the corresponding statement for one row. If all four contacts share
one assignment, the previous reduction applies. With two assignment groups,
all the active scores are zero before forming differences. Each group has a
common complex factor, so preserving its zero scores requires at most one
real equation. The movement preserves the maximum zero and adds a contact.

Here the two projective sets are disjoint. A common root would give six
zero products and hence six contacts. The three fixed column points can
be made noncollinear by sending an opposite root outside their circle to
infinity. If every row root were on that circle, take all row roots and the
fixed columns to real coordinates and absorb the complex functional
multiplier in the moving column representative. In each of the two
assignment groups with a zero score, the real part of that representative
would then have zero bracket with a different real row root. Two distinct
row roots force both its real coordinates to vanish, making every projected
score zero. This contradicts exactly four contacts and proves that the
required opposite root exists. The three fixed columns are outside the
opposite set, so the finite-chart argument also applies at the endpoint.

There is also a direct bound at maximum zero when one row uses exactly
three columns among the four contacts, and its row root and those three
column points are outside a common generalized circle. Take all eight
roots finite. Write \(h_\sigma=\Re(\eta Z_\sigma)\), with
\(\eta Z_\sigma=i t_\sigma\) at the contacts. Every \(t_\sigma\) is nonzero,
since any common root would give six contacts.

If no variation of the complex coordinates and multiplier makes all four
active scores strictly decrease to first order, finite-dimensional
separation gives a nonzero nonnegative combination of their differentials
equal to zero. Multiply each coefficient by its corresponding
\(t_\sigma\) and call the resulting real coefficients \(\lambda_\sigma\).
The multiplier and the row-coordinate variations give
\(\sum\lambda_\sigma=0\) and
\(\sum\lambda_\sigma/(a_i-b_{\sigma(i)})=0\) for every row \(i\).
For the selected row, the three reciprocals are noncollinear because the
four projective points are outside a common circle. The three grouped
coefficient sums must therefore be zero. The two singleton coefficients
vanish and the other two are opposite. Another row distinguishes those
two permutations, making their reciprocals different and forcing both
remaining coefficients to vanish. This contradicts the nonzero combination.

The resulting variation makes all 24 scores strictly negative, since the
other scores already have strict gaps at the original data. Drury's
order-four external vertices theorem gives the support bound there, and
continuity gives the original zero-height bound. One can likewise perturb
the multiplier alone if the four nonzero contact values \(t_\sigma\) share
a sign. [Drury, Theorem 1.1](https://ftp.gwdg.de/pub/EMIS/journals/ELA/ela-articles/vol11_pp180-191.pdf)

Lean checks the linear movement, the common-factor rank drop and the
two-direction multiplier test. An exact enumeration with the existing
block-function rays finds 4,272 closed four-contact sets in 11 row-column
orbits with a shared assignment among at least three contacts. The full
combinatorial list has 9,792 sets in 36 orbits. The zero-height condition
adds 3,474 eligible patterns in 15 further orbits. Higher-contact support
and the remaining four-contact directions still require bounds.
[ParametricGram.lean](ParametricGram.lean) · [ParametricGram.py](ParametricGram.py)
