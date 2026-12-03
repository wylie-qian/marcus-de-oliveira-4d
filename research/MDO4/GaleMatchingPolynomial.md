# A complementary-minor formula for the signed matching polynomial

One quartic in 35 complementary minor products recovers the oriented polynomial
\(q\) on all 276 canonical supports with at most six ordinary axes. Its
normalization is \(q(e)=1\), so the factor denoted by \(Q\) in the classification
is \(4q\). The formula uses 48 discriminants and no Hessian determinant.
An independent integer polynomial computation agrees with all 76,509 terms in
the stored Lean tables for four, five and six axes. [Exact checker](GaleMatchingPolynomial.py) · [Independent determinant calculation](EliminantSections.md)

## The quartic

Number eight binary vectors from 0 to 7. For a perfect matching \(m\), let
\(L_m\) be its integer linear form in the fourteen standard bipartite matching
scores. On a complex configuration this form applied to the real coordinates
is the real part of the product of the four brackets. For a sorted
four-subset \(I=(i,j,k,l)\), write \(p_I=(ij)(kl)\), \(r_I=(ik)(jl)\), and
write \(J=I^c\). Set

\[
 Y_I=L_{p_Ir_J}L_{r_Ip_J}-L_{p_Ip_J}L_{r_Ir_J}.
\]

There are 35 values since \(Y_I=Y_J\). On a configuration they equal
\(\nu_I\nu_J\), where \(\nu_I\) is the imaginary part of the product of
the \(p_I\) bracket monomial and the conjugate of the \(r_I\) monomial.
The \(\nu_I\) have a common nonzero scalar multiple equal to the oriented
four-vector minors of the columns \(P_i\otimes\overline{P_i}\).
The Lean straightening proof realizes all 105 forms on one common array
of eight vectors for each rank-at-most-two matrix. [Matching coordinates](GaleMatchingCoordinates.lean) · [Rectangle and tensor identities](PairedMatchingDiscriminant.lean)

Choose disjoint pairs \(ab,cd\), and let \(s,t,u,v\) be the remaining
four labels in increasing order. Define

\[
 X=Y_{abst}Y_{abuv},\quad Y=Y_{absu}Y_{abtv},\quad
 Z=Y_{absv}Y_{abtu},\qquad \Delta_{ab|cd}=(X-Y-Z)^2-4YZ .
\]

Sort each four-subset in this formula. Fix
\(m_*=\{01,23,47,56\}\). For every choice of one endpoint per edge,
sort the four chosen labels as \(a,b,c,d\), and let \(n\) count the
second endpoints chosen. The quartic is

\[
 R=\sum_{\rm choices}(-1)^n
   (\Delta_{ab|cd}+\Delta_{ac|bd}+\Delta_{ad|bc}).
\]

For eight arbitrary four-vectors, substitution of
\(Y_I=[I][I^c]\) gives \(R=0\). The exact checker takes the first four
columns to be the identity and the other four to have sixteen independent
entries. It expands the determinants over the integers and verifies the
zero polynomial. For invertible first block \(B\), multiplication of all
columns by \(B^{-1}\) scales \(R\) by \((\det B)^{-8}\). For singular
\(B\), replacing it by \(B+tI\) gives a polynomial in \(t\) that vanishes
away from finitely many points and hence also at zero. This proves the
identity for all real or complex columns. The identity applies to every
complex binary configuration by the preceding tensor formula.

The fixed Lean kernel also checks the real-matrix identity and the complex
binary configuration identity by a direct oriented-volume proof. It checks
that every covering ordered rectangle on one rank-two score comes from
the same binary configuration. Together they give `scoreQuartic_zero` on
the fourteen original real matching scores without any polynomial or
nondegeneracy hypothesis. [Oriented-volume quartic](GaleVolumeQuartic.lean) · [Ordered score rectangles](GaleScoreRectangle.lean) · [Spectral vanishing](GaleSpectralQuartic.lean)

The indexed formula agrees with this geometric expression for every real
score. Lean checks the orientations of all 288 rectangle occurrences and
the 48 discriminant indices. It also identifies the original quadratic and
cubic invariants with the two signed matching sums used by the exact checker,
over any commutative ring. On row 88 at \((1,2,3,4,5,6)\), the original
invariants and the indexed formula give the signed value \(-2,052,864\),
with both height divisions and the last cross-product checked in the kernel.
[Index comparison](GaleIndexedQuartic.lean) · [Signed invariants](GaleCubicSum.lean) · [Normalized gaps and exact orientation](GaleIndexedGap.lean)

Both height divisions are exact on the full integer lattice. The signed
linear matching sum vanishes, as does the linear sum weighted by the common
height. The congruences \(a^3\equiv a\bmod 6\) and \(a^2\equiv a\bmod 2\)
therefore give \(6\mid C(g)\) and \(2\mid K(g)\) for all integer \(g\).
[Lean integrality proof](GaleIntegralHeight.lean)

## Eliminating the common height

For a gap \(g\) let \(k=K(g)/2\), \(h=C(g)/6\) in the spectral cubic
conventions, and \(\ell=L_{m_*}(g)\). If \(x=t\mathbf1-g\), every
rectangle is affine in \(t\) since \(Y_I(\mathbf1)=0\). Consequently
five exact evaluations determine \(R(t\mathbf1-g)\). The checker obtains
the polynomial identities

\[
 \begin{aligned}
 R(t\mathbf1-g)&=A+tB+t^2 kD+t^3 k^2E, &E&=-24\ell,\\
 -12\ell\,q(g)&=kA+hB+h^2D+h^3E .
 \end{aligned}
\]

The divisions defining \(D,E,q\) have zero remainder as multivariate
polynomial divisions. The calculation uses thirteen independent coordinates
for the block space modulo constants. It interpolates all 24 scores and
checks full rank after adjoining \(\mathbf1\). Adding \(z\mathbf1\) to
\(g\) preserves \(k,\ell\), replaces \(h\) by \(h+zk\), and replaces
\(t\) in the old quartic by \(t-z\). Thus \(kR((h/k)\mathbf1-g)\)
is translation invariant wherever \(k\ne0\), and the polynomial identity
extends this invariance to \(k=0\).

On a genuine gap with common height \(t\), the rank-two spectral cubic
gives \(h=kt\). Substitution gives \(-12\ell q=kR(t\mathbf1-g)=0\),
including at \(k=0\). On the normalized cone the selected matching has
\(\ell=-1-x_1-x_{11}-x_{12}<0\) in the zero-based ordinary-axis
numbering. In particular \(q\) vanishes on every normalized genuine gap.
Lean proves the height relation, the coefficient expansion of an individual
discriminant and the elimination implication under its explicit quartic and
coefficient identities. Exact multivariate arithmetic verifies the global
divisions. Lean also gives the cubic and quartic height coefficients from
their rectangle slopes and paired means. [Lean height and elimination lemmas](GaleQuarticHeight.lean) · [Indexed height coefficients](GaleCubicHeight.lean) · [Global factor identities](GaleHeightFactors.py)

Lean also verifies the selected linear form on the full canonical cone and
the homogeneous identity \(R(h\mathbf1-kg)=0\) on every genuine gap.
A second route to singular gaps only needs a continuous function \(F\)
and the global comparison \(R(h\mathbf1-kg)=-12k^7F(g)\). The kernel
checks that these two explicit hypotheses imply \(F(g)=0\) on every
rank-two gap by density of the nonzero quadratic locus. The proposed
factor for this comparison is \(F=\ell q\). [Orientation on the canonical cone](GaleCanonicalMatching.lean) · [Scaled spectral identity](GaleSpectralQuartic.lean) · [Extension at zero quadratic height](GaleQuarticContinuity.lean)

The theorem `GaleCanonicalBudget.canonical_budget_of_sign_or_exclusion` applies
this identity to the exact canonical budget used by the original H2.
It normalizes the rank-two realization by its positive exceptional
coefficient and cancels the strictly negative selected matching. Its
case premise concerns genuine unitary weights and at most six positive
ordinary coefficients. Each case can establish a nonzero sign or exclude
a rank-two realization of the gap. The global identity for the supplied
continuous function and the case premise are explicit arguments. Fixed
Lean compiled the bridge in 27.30 seconds and audited its three theorems
with `propext`, `Classical.choice` and `Quot.sound`. [Canonical budget bridge](GaleCanonicalBudget.lean) · [Canonical budget statement](SevenContactTarget.lean)

## Recovering signed coefficients in the kernel

For \(y=h\mathbf1-kg\), homogeneity in the matching scores gives
\[
 R(y)=12k^6 L_{m_*}(y)q(g).
\]
At the radix point \(x_i=256^{4^{s-1-i}}\), the exponent tuple
\(\alpha\) has address \(\sum_i\alpha_i4^{s-1-i}\). A stored coefficient
\(c\) contributes \(c\) times 256 to the power of that address. The
kernel checks the sparse list for strictly increasing in-range addresses,
recoverable exponents and nonzero coefficients between \(-128\) and 127.
The generic reconstruction theorem proves that equality after multiplying
by the nonzero denominator gives the complete ordered list of signed
terms. It skips each run of zero digits at once. [Integer quartic](GaleSectionValue.lean) · [Sparse reconstruction and exact division](GalePackedNumber.lean)

For arbitrary integer axes and coordinates,
`GaleEvaluationCorrect.scaledEvaluation_eq` identifies both computed
integers with the original quadratic and cubic heights, selected matching
and geometric quartic. The height numerators are divisible by two and six
on the entire integer lattice. As an orientation check, the original
geometric formula gives \(-2{,}052{,}864\) at \((1,2,3,4,5,6)\) in six-axis
row 88. [Evaluator comparison](GaleEvaluationCorrect.lean) · [Integral heights](GaleIntegralHeight.lean) · [Signed row 88](GaleIndexedGap.lean)

Lean checked all 216 stored sections against this geometric evaluator.
For each row the public theorem gives the exact ordered list recovered
from the radix point and the equality of the geometric numerator to its
nonzero denominator times the packed list. Together these cover 76,509
signed coefficients. The fixed single-thread run took 793.33 seconds
with the dependencies already compiled. A fresh import audited all
three theorems in 23.13 seconds with the three axioms listed above.
The all-point polynomial comparisons use the separate exact multivariate
calculation. [All 216 section certificates](GaleSectionValueChecks.lean)

## Varying one physical block

Let \(e\) be one of the thirteen ordinary block directions and \(Y_j\)
one of the 35 rectangles. All 455 values \(Y_j(e)\) are zero, so
\(Y_j(g+t e)=Y_j(g)+t v_j\). Fixed Lean verifies the 455 null values
and derives the five coefficients of \(R(g+t e)\) over every commutative
ring and for every base score \(g\). The module compiled in 28.36 seconds
and all four public results passed the three-axiom audit. [Ordinary-axis theorem](GaleAxisDegree.lean)

The 35 linear forms \(v_j\) have rank
four for each choice of \(e\). Choose the first four independent rows
in the stored order and call their values \(u_0,u_1,u_2,u_3\). The
other rows are integral linear combinations with coefficients in
\(\{-1,0,1\}\). Direct comparison of all fourteen columns gives the
same forms at every score \(g\). Substitution into the 48 discriminants
gives the coefficient of \(t^4\) in \(R(g+t e)\) as

\[
12 L_{m_*}(e)(u_0u_3-u_1u_2)^2.
\]

On ten axes this coefficient vanishes identically. On axes 1, 11 and 12
it is minus twelve times the displayed square. The thirteen physical
directions and the constant direction form a change-of-basis matrix of
determinant three. The exact checker tests these statements with four
independent polynomial variables after the full matrix comparison.
Lean checks the 6,370 entries of the thirteen slope factorizations and
a unit minor for each of them. Its theorem `heightCoefficient_ordinary`
gives the displayed coefficient at every base score over any commutative
ring. The real sign and the ten vanishing cases follow in the same file.
The fixed build took 92.47 seconds. [Coefficient and sign theorems](GaleAxisLeading.lean) · [Axis profiles](GaleAxisProfiles.py)

## Reproduction

### Projecting the height restriction onto sixteen characters

The four row and column translation bits fix the four intercepts and the height.
They act on entry \(z_{ij}\), for \(1\leq i,j\leq3\), by the character with
index \(4i+j\). Over the integer polynomial ring in all fourteen chart and
height variables, this permutes the 35 rectangles up to sign. The three
rectangle products in each discriminant acquire the same sign. The resulting
action on all 48 signed discriminants has four orbits of size four and four
of size eight. [Integer action and orbit verification](GaleHeightCharacters.py)

For each representative let \(X,Y,Z\) be its three rectangle products. A
subscript \(\chi\) selects the monomials with that character. Orthogonality
gives the contribution of an orbit of size \(m\) and sign \(e\) as

\[
m e \sum_{\chi}\big((X_\chi-Y_\chi-Z_\chi)^2-4Y_\chi Z_\chi\big).
\]

The Lean theorem `indexedQuartic_components` proves the equivalent
denominator-cleared identity for the original indexed quartic over every
commutative ring. Its components are unnormalized Walsh sums of the actual
rectangle products. The coefficient on the left is 256. The proof checks the
term signs, their multiplicities and the scalar-product identity. Both public
theorems passed the three-axiom audit. [Lean definitions and proof](GaleCharacterQuartic.lean)

On \(a=-b-c\), the exact Python replay derives all 128 Lean samples and
identifies their normalized components with these character projections.
After forming the paired rectangles, the number of monomial pairs in the
last products drops from 7,294,512 to 131,330. Their sum is
\((h-kt)(U-24tkS)\), with 1,742 constant terms, 398 linear terms in the
height and 58 quadratic terms. This last comparison has an integer-polynomial
certificate in Python. Its lift to a Lean identity at all chart coordinates
is still required by this route. [Exact replay](GaleHeightCharacters.py) · [Height factors](GaleHeightFactors.py)

### Commands

From the repository root with `python-flint==0.9.0`, run

```
python -B -OO research/MDO4/GaleMatchingPolynomial.py
python -B -OO research/MDO4/GaleMatchingOrbits.py
python -B -OO research/MDO4/GaleAxisProfiles.py
python -B -OO research/MDO4/GaleHeightCharacters.py
```

To compile the spectral and canonical theorems from source and audit their
public dependencies, use the repository-pinned Lean toolchain and run

```sh
python -B research/MDO4/verify.py --lean-only GaleCanonicalMatching GaleQuarticContinuity
python -B research/MDO4/verify.py --lean-only GaleSectionValueChecks GaleCanonicalBudget
python -B research/MDO4/verify.py --lean-only GaleAxisLeading
python -B research/MDO4/verify.py --lean-only GaleCharacterQuartic
```

The ordered coefficient lists for all 276 sections have SHA-256
`1501f220efc17b2e1b5720acd596f22f7db01b6572f3187364e75af352ec002e`.
The comparison with the stored tables checks 3,197 terms in 40 four-axis
rows, 15,621 terms in 73 five-axis rows and 57,691 terms in 103 six-axis rows.

In the rational Fourier coordinates of the affine action of
\(\mathbb F_2^2\rtimes S_3\), \(q\) has 7,784 terms, each of total degree
nine. Changing the two triples of intercepts to cyclic Fourier coordinates
over the Eisenstein integers gives 10,924 terms. Independent permutations
of the three row and column characters, together with transposition, give
231 signed orbits. The second script verifies that the orbits reconstruct
every coefficient. The optional `--write FILE` emits a 9,579-byte JSON
list with SHA-256 `b5b65477560f75acde5b454cd949e7b7299994f280b993d170b6aa6f57f422a8`.
This measures the coefficient data alone. The full standalone proof also
needs the rank-two vanishing theorem, the signs on the strict unitary
budget, and the composition with the original reductions. [Orbit checker](GaleMatchingOrbits.py) · [Official entry checks](OriginalEntries.md)
