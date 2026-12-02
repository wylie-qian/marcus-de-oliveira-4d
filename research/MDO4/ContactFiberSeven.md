# Reducing support to contact evaluation rank at least seven

For a fixed unitary and an ordered triple of retained rows, it suffices to
check lifted support in directions with contact evaluation rank at least
seven. Any strict violation at lower rank moves to one with higher rank at
finite spectral nodes for the same unitary and the same row order. The
excess stays strictly positive.

Label the retained rows \(0,1,2\), and set
\[
z_\sigma(c,\alpha,\beta)
=c_{\sigma(0)}(1+c_{\sigma(1)})(\alpha+\beta c_{\sigma(2)}),
\qquad (c,\alpha,\beta)\in\mathbb C^6.
\]
The real parts of these scores are the values of a lifted support
functional. Write \(w_\sigma\) for the real determinant weights of the
fixed unitary. They have total one, singleton marginals \(B_{ia}=|U_{ia}|^2\)
and nonnegative block masses for each pair of equicardinal index sets.
[Weights.lean](Weights.lean) · [PairMarginal.lean](PairMarginal.lean)

Let \(K\) be the complex span of the singleton indicators
\(\mathbf1_{\sigma(i)=a}\) and the two-element block indicators
\(\mathbf1_{\sigma(I)=J}\). It contains the constants and all the scores
above by expanding the product. We call the permutations maximizing
\(\Re z_\sigma\) the contacts. Their rank is the rank of their evaluations
on \(K\). [ContactFiber.md](ContactFiber.md)

## A rank-two limit and its real support bound

Let \(X\) consist of all arrays \(Z_\sigma=\prod_i A_{i,\sigma(i)}\) for
complex \(4\times4\) matrices \(A\) of rank at most two. These arrays are in
\(K\) by expanding a rank-two factorization into the two terms in each row.
The row subset using the first term contributes a factor depending only
on its matched column subset. Subsets of size three use the complementary
singleton. The lifted scores are in \(X\), using matrix rows \(c\),
\(1+c\), \(\alpha+\beta c\), and \(1\).

The lifted chart is dense in \(X\) even with its retained rows fixed.
Write a factorization \(A_{ij}=u_i(v_j)\) using four linear forms and
four vectors in \(\mathbb C^2\). On a dense open set \(u_0,u_3\) are
independent, \(u_1=a u_0+b u_3\) has \(ab\ne0\), and all
\(u_3(v_j)\ne0\). Divide column \(j\) by \(u_3(v_j)\) and set
\(c_j=a u_0(v_j)/(b u_3(v_j))\). The four resulting rows are
\((b/a)c,\ b(1+c),\ \alpha+\beta c,\ 1\) for suitable
\(\alpha,\beta\), since \(u_0,u_3\) span the forms. Every original
permutation product is the same scalar \((b^2/a)\prod_j u_3(v_j)\)
times the corresponding lifted score. Absorb that scalar into
\(\alpha,\beta\). Approximating the factors by this open set shows
that any strict failure on \(X\) also occurs in finite chart parameters.
The chart's complex polynomial matching equations likewise hold on
all of \(X\). [Formal chart equations](SpectralMatching.lean)

The cone \(X\) is closed in the Euclidean topology. For a convergent
sequence of its arrays with a nonzero limit, relabel the columns so that
the identity product has nonzero limit. Divide each matrix row by its
diagonal entry. For all sufficiently late terms the resulting matrices
\(B\) have diagonal one and permutation products bounded in absolute value
by a common \(R\ge1\). Put an edge \(i\to j\) of weight
\(\log R-\log|B_{ij}|\) for each nonzero entry. Every directed simple
cycle, together with the remaining diagonal positions, gives a
permutation, so the cycle has nonnegative total weight. Add a source
with a zero-weight edge to every vertex and take shortest path distances
\(p_i\). The inequalities \(p_j\le p_i+\log R-\log|B_{ij}|\) show that
multiplication of row \(i\) by \(e^{-p_i}\) and column \(j\) by \(e^{p_j}\)
bounds each entry by \(R\). This scaling preserves every permutation
product. A convergent matrix subsequence has rank at most two. Multiply
one row of its limit by the limiting identity product to restore the
original normalization. The zero array also belongs to \(X\). The Lean
proof chooses a largest matching and bounds the normalized entries
using simple paths. It proves both bounded representability and closedness
of the rank-two image. [Closed product cone](ProductCone.md)

Every real array in \(X\) obeys the permutation interval bound for the
weights of a unitary. To prove this, again normalize a nonzero matching
as the diagonal and divide each row by its diagonal entry. Here the
product of the diagonal entries is real. Column relabeling also relabels
the weights of the unitary. On the directed graph of nonzero matrix
entries, the phases of the entries modulo \(\pi\) sum to zero around
every directed cycle, by completing it with diagonal entries. If the
graph is strongly connected, fix a vertex and sum phases along directed
paths from it. Return paths give path independence modulo \(\pi\).
The phases of the entries are then differences of vertex phases.
Opposite row and column phase scalings make the matrix real while
preserving its permutation products.

With more than one strongly connected component the matrix is block
upper triangular in a common ordering of rows and columns. Its rank is
at least the sum of the diagonal block ranks, by choosing a nonsingular
minor within each block. Since the diagonal entries are one, there are
exactly two diagonal blocks and both have rank one. Any nonzero
permutation product uses entries only within the components. Every
within-component product is one, as a rank-one block of diagonal one
has entries \(u_i/u_j\). The score array is the indicator of preserving the
two components, multiplied by the real normalization scalar. Its
weighted mean lies in the permutation interval by nonnegativity of the
block masses and their sum one. The all-zero array also obeys the bound.

A real matrix of rank at most two and with a nonzero permutation product
has a factorization \(A_{ij}=[a_i,b_j]\) in nonzero real binary vectors,
where brackets denote the \(2\times2\) determinant. Choose a real linear
form nonzero on all eight vectors as the first coordinate in a common
change of basis. Factoring out the first coordinates expresses every
permutation product as a common real scalar times
\(\prod_i(x_i+y_{\sigma(i)})\) for real \(x,y\). The weighted mean of these
products is \(\det(D_x+U D_y U^*)\), by expanding
\(\det(D_x U+U D_y)\overline{\det U}\) and taking real parts.
Fiedler's two-sided Hermitian determinant bound puts the mean in the
permutation interval, also after multiplication by the real scalar.
In Lean, `exists_real_representative` proves the real-entry representation
with the original labels. In the reducible case the representative is the
matrix of the equivalence relation defined by the two blocks.
`real_product_bounds` then applies the finite-dimensional Hermitian
interval theorem to either representation.
[Real representation](RealProducts.lean) · [Hermitian interval proof](HermitianInterval.md) · [Real product bound](ContactLimit.lean) · [Fiedler](https://doi.org/10.1090/S0002-9939-1971-0286814-1)

## Removing a common constant at the limit

For disjoint row transpositions \(s,t\) and any permutation \(\sigma\) let
\[
q(x)=x_\sigma x_{\sigma st}-x_{\sigma s}x_{\sigma t},
\qquad
\Gamma(x)=x_\sigma+x_{\sigma st}-x_{\sigma s}-x_{\sigma t}.
\]
The indices act by composition with row permutations on the right.
The two terms in \(q(Z)\) contain the same matrix entries whenever
\(Z\) is a product array, so \(q(Z)=0\). The identity
\(q(x+k\mathbf1)=q(x)+k\Gamma(x)\)
allows us to recover a bounded common coordinate from differences
as soon as one \(\Gamma\) is nonzero.

On \(K\), the common kernel of the operators \(\Gamma\) is the singleton
span. In fact, if \(I,J\) each have two elements, the difference between
the two indicators \(\mathbf1_{\sigma(I)=J}\) and
\(\mathbf1_{\sigma(I)=J^c}\) is \(|\sigma(I)\cap J|-1\), a singleton
combination. Their sum depends only on the induced permutation of the
three partitions of the index set into complementary pairs. Thus each
element of \(K\) is a singleton combination plus a function \(F\) of this
induced permutation. Each \(\Gamma\) vanishes on singleton indicators.
The disjoint transpositions \(s,t\) induce the same transposition
\(\tau\) of the three partitions, so on \(F\) the corresponding
\(\Gamma\) is \(2(F(u)-F(u\tau))\) at the induced permutation \(u\).
The induced transpositions generate the permutation group of the
partitions, forcing \(F\) to be constant if every \(\Gamma\) vanishes.

For any real singleton combination, the Birkhoff decomposition of
\((B_{ia})\) gives a probability law with the same weighted mean.
In particular, if \(r\in K\) is real, \(\max_\sigma r_\sigma=0\), and
\(\sum_\sigma w_\sigma r_\sigma>0\), some \(\Gamma(r)\) is nonzero.
Lean checks the multiplicative rectangle identities and the assignment
support bound. It also verifies that fourteen independent rectangle
differences give the assignment kernel for arbitrary arrays on the
twenty-four permutations. [SpectralBoundary.lean](SpectralBoundary.lean)

## Continuation in the finite spectral parameters

At a violating point \(p\in\mathbb C^6\) let \(S\) be the set of contacts
and choose \(\rho\in S\). Put \(d_\sigma=z_\sigma-z_\rho\) and
\(L=\sum_\sigma w_\sigma d_\sigma\), so \(\Re L(p)>0\). Let \(r\le6\)
be the contact evaluation rank on \(K\). The differences of the contact
evaluations with the evaluation at \(\rho\) span a space of dimension
\(r-1\), since evaluation on the constant array gives one at each
contact. Fix a basis of the corresponding complex differences
\(d_\sigma\) at their values at \(p\). An irreducible component of the
resulting affine fiber through \(p\) has dimension at least one by
Krull's height theorem. Every old contact difference is fixed.
[Dimension](https://stacks.math.columbia.edu/tag/00KD)

If the component has dimension at least two, further fixing \(L=L(p)\)
leaves a positive-dimensional component through \(p\). If \(L\) is
already constant, use the component as it is. The original nodes are
distinct by the repeated-node theorem and the functional is nonzero.
The singleton-fiber property for all the complex differences implies
some remaining \(d_\sigma\) is nonconstant on this positive-dimensional
component. Its image is cofinite in \(\mathbb C\) by Chevalley's theorem.
The component is Euclidean connected, so
\(\max_{\sigma\notin S}\Re d_\sigma\) reaches zero between its negative
value at \(p\) and a positive value. This adds a contact at positive
excess.
[Connectedness and parameter recovery](ContactFiber.md) · [Repeated.lean](Repeated.lean)

It remains to consider an irreducible affine curve on which \(L\) is
nonconstant. Normalize its projective closure to obtain a compact Riemann
surface. The coordinate functions of the affine curve and their
polynomials \(L,z_\sigma,d_\sigma\) extend meromorphically to this surface.
From the right half-plane delete the finite critical values of \(L\)
and its finite values at points absent from the affine normalization.
Over the resulting domain \(L\) is an unramified finite covering, with
every preimage in the affine normalization. Choose a point above this
domain near a lift of \(p\) where \(\Re L>0\) and every remaining
\(\Re d_\sigma<0\). This is possible by continuity and the open mapping
theorem for nonconstant holomorphic functions. The connected covering
component through this point maps onto the entire punctured half-plane
by path lifting.

If no new contact occurs in this component, every remaining difference
has strictly negative real part throughout. A first zero of their
maximum along a path would add a contact with positive excess. Take
\(R>0\) larger than the real parts of the finitely many deleted values.
Over \(L=R+z\), \(\Re z>0\), choose a sheet of this component. The
half-plane is simply connected and the projection is locally biholomorphic,
so this sheet gives single-valued holomorphic differences \(d_\sigma(z)\).

For each \(F=1-d_\sigma\) the disk Schwarz lemma in half-plane
coordinates gives, at positive real \(t,x\),
\[
 |F(x)-F(t)|^2xt \le (x-t)^2\Re F(x)\Re F(t).
\]
Set \(x=n+1\). Taking \(t=1\) bounds \(|F(x)|/x\) by \(3|F(1)|\).
Select a common convergent subsequence for the 24 normalized functions
and denote one coordinate limit by \(a\). For fixed \(t\), division of
the two-point inequality by \(x^3t\) gives
\(|a|^2\le\Re a\,\Re F(t)/t\) after taking the limit.
Now let \(t\) run through the same subsequence. Then
\(|a|^2\le(\Re a)^2\), so \(a\) is real and nonnegative. The corresponding
limits \(v_\sigma=\lim d_\sigma(x)/x\) are real and nonpositive, with
\(v_\rho=0\). The identity \(\sum w_\sigma d_\sigma=R+x\) gives
\[
\sum_\sigma w_\sigma v_\sigma=1.
\]
The limit is in \(K\), so some \(\Gamma(v)\ne0\) by the singleton bound.
For that choice of \(q,\Gamma\), the matching product identity gives
\[
0=q(Z/x)=q(d/x)+(Z_\rho/x)\Gamma(d/x).
\]
Here \(Z\) denotes the uncentered matching array. Thus
\(Z_\rho/x\to-q(v)/\Gamma(v)\in\mathbb R\), and \(Z/x\) has a
real limit in the closed cone \(X\). Its difference array is \(v\).
The real rank-two support bound, together with total weight one,
gives \(\sum_\sigma w_\sigma v_\sigma\le0\), a contradiction.
The Lean theorem `no_positive_centered_limit` proves this implication
for every nontrivial filter and every family of complex matrices of
rank at most two, keeping the original unitary fixed.
[Centered-limit proof](ContactLimit.lean)

Lean also proves the half-plane estimate, the simultaneous real limits
and their contradiction with positive normalized unitary excess for
any such holomorphic sheet. [Schwarz–Pick estimate](HalfPlanePick.lean) · [Half-plane support bound](HalfPlaneLimit.lean)

An additional contact therefore occurs in the original affine fiber at
positive excess. Its evaluation on \(K\) increases the contact rank.
If the evaluation were a linear combination of the old evaluations,
the coefficients would sum to one by applying it to the constant
array. Its difference from the value at \(\rho\) would be the same
linear combination of the fixed differences. It would already have
been a contact at \(p\). Iteration reaches rank at least seven, with
the same unitary weights and the same retained rows at every step.
For the seven-cardinality conclusion alone, fix all \(|S|-1\) old
differences whenever \(|S|\le6\). A new contact strictly increases
\(|S|\), so iteration terminates without computing an evaluation rank.
In the six polynomial coordinates, `regular_of_failure` supplies the
distinct nodes and nonzero functional, and `centered_separates` proves
point separation. With at most five contacts, `fixed_excess_component`
produces a prime component through the starting point on which the old
contacts and complex excess stay fixed and another height becomes positive.
`gain_on_preconnected_fiber` turns such a crossing into a strict
increase of the contact set on a connected fiber. For a sheet using the
nonconstant excess as parameter, `positive_height_on_sheet` supplies
the positive height. [Finite-chart statements](ContactGrowth.lean)
