# Direct budgets from matching rectangles

The canonical rectangle has vertices \(2143,3142,2413,3412\). Its opposite vertices are obtained by disjoint row transpositions. Its four maximal heights remain equal to the common height \(M\) throughout the face with ordinary axes \(\{2,3,4,5,6,9,10,11,12\}\), using zero-based indices.

The four complex products \(u,v,w,z\) satisfy \(uz=vw\). When each has real part \(M\ne0\), the imaginary part of this identity equates the sums of the opposite imaginary coordinates. The real part equates their products. Thus \(u=v\) or \(u=w\). The two matching products on the resulting edge have a common nonzero complementary factor. Cancelling it gives a vanishing two-by-two minor with nonzero pivot. [Rectangle and matrix identities](ContactRectangleIdentity.lean)

For a matrix of rank at most two, let \(A_{ia}\ne0\) and \(A_{ia}A_{jb}=A_{ib}A_{ja}\). Expanding each three-by-three minor on rows \(i,j,l\) and columns \(a,b,k\) gives

\[
(A_{ia}A_{jk}-A_{ja}A_{ik})(A_{ia}A_{lb}-A_{ib}A_{la})=0.
\]

If the first factor vanishes for all \(k\), the matching products are invariant under swapping rows \(i,j\). Otherwise the second factor vanishes for all \(l\), giving invariance under swapping columns \(a,b\).

The normalized cubic on the rectangle face has nonnegative coefficients and exceptional term \(6\mu^3>0\). Since \(C(M\mathbf1-g)=3M K(g)-C(g)=0\) for a real matching score, the common height is nonzero. The possible row or column exchanges are the pairs \(1,4\) and \(2,3\). Each sends the identity matching to the same transposition in either convention. The gap at the identity exceeds the gap there by \(\mu(1+x_3+x_6)\) or \(\mu(1+x_4+x_5)\), respectively. This contradicts the matching symmetry and excludes the entire rectangle face before applying the unitary budget. [Cubic and gap checks](ContactRectangleBudget.lean)

The finite symmetry check transfers the result to fifteen six-axis sections and all their lower-support faces. The section and support-boundary theorems use the same budget statement as the determinant-based checks. [Fifteen sections](ContactRectangleRows.lean)

## Which sections have a rectangle throughout their domain?

There are eighteen multiplicative rectangles in a four-by-four matrix.
Choose the other row in the row pair containing row zero, then choose two
of the four columns for that pair. Each choice gives four permutations.
`corners_spec` checks them against the original permutation numbering.

On a six-axis section the normalized gap is the exceptional profile plus
a linear combination of six ordinary block indicators. The four gap
values agree at every nonnegative coefficient vector exactly when all
seven profiles are constant on the four corners. Evaluate first at the
origin, then at the six coordinate unit vectors to recover each profile.
Conversely, adding constant profiles preserves their equality. Lean
checks all eighteen rectangles against all 103 sections. Exactly the
fifteen rows in `ContactRectangleRows.cases` pass, even when a common
height below the maximum is allowed. This classification concerns
equalities throughout a section. Additional equalities at particular
coefficient values require their own argument. [Exact classification](FlatMatchingRectangles.lean)
