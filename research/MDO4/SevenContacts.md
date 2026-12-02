# The remaining seven-contact tests

The first coefficient test excludes twelve of the 106 seven-contact patterns.
The subsequent tests exclude the other 94 using the exact number of maximizers
and the unitary budget. Each test ranges over all four-dimensional unitaries
and all complex rank-at-most-two score matrices. [Complete classification](ContactBudgets.md)

Let \(S\) be one representative, \(Z\) a complex matrix of rank at most
two, and \(h_\sigma=\Re\prod_i Z_{i,\sigma(i)}\). Let \(e\) be Holden's
exceptional function at the identity with the plus sign. The test is

\[
\begin{gathered}
\mathbb E_U e<0,\qquad h_\sigma\le M\ \text{for all }\sigma,\qquad
h_s=M\ \text{for all }s\in S\\
\Longrightarrow\qquad \mathbb E_U h\le M .
\end{gathered}
\]

Here \(\mathbb E_U\) uses the original signed unitary weights. If a
violation exists, the fiber argument gives one of contact evaluation
rank at least seven. The gap \(M-h\) lies in the fourteen-dimensional
space of block functions and is nonnegative at each permutation.
In its decomposition into the 82 extreme rays, some ray of positive
coefficient has strictly negative expectation. The singleton and pair
block expectations are squared moduli, hence this ray is exceptional.
Every maximizing permutation belongs to its zero set because each
summand of the gap is pointwise nonnegative.
[Seven-contact reduction](ContactFiberSeven.md) · [Extreme-ray enumeration](BlockCone.py) · [Unitary block identities](PairMarginal.lean)

Row and column relabeling and matrix transposition carry both \(Z\)
and \(U\) to matrices of the same kind. They permute the scores and
their signed weights together. These operations act transitively on
the 48 exceptional rays. After fixing \(e\), its 13 zero permutations
have linearly independent block evaluations and contain
\(\binom{13}{7}=1716\) seven-element subsets. The 24 symmetries fixing
\(e\) partition those subsets into 106 classes. A gap with more
maximizers meets at least one of the same tests. The converse follows
from full support in the closed rank-two model, equivalent by density
to the original all-ordered-triples test and hence, with the merged
H1, to H2. The fixed-unitary fiber argument preserves the retained row
order when searching for a violation in the finite chart.
[Rank-two model](ContactFiberSeven.md) · [Equivalences in Lean](SevenContactTarget.lean)

The tables for all 24 stabilizer elements are checked in the kernel. For
each vertex the action is conjugation by a four-label permutation, with
inversion before conjugation for the transposed matrices. It fixes the
exceptional block and permutes the thirteen ordinary indicators. The
resulting budget equivalence applies to the actual score and unitary
matrices in both directions. [Permutation tables](ContactOrbitData.lean) · [Budget equivalence](BudgetSymmetry.lean)

## Positivity of the spectral polynomial

For each of the thirteen zero permutations \(s\), one ordinary block
indicator \(T_s\) restricts to its coordinate indicator on the zero
set. For the three double transpositions and four chosen three-cycles
the value at the identity is one. For the six four-cycles it is zero.
The identity and the thirteen zero-set evaluations determine the
whole block function. Thus \(g=\mu e+\sum_sg_sT_s\). Each \(T_s\) has
nonnegative mean, so strict failure forces \(\mu>0\). Divide by
\(\mu\) and write \(g=e+2\sum_s x_s T_s\) with \(x_s\ge0\).
[Signed replacement and degree-nine equation](HoldenAxes.md)

The polynomial \(Q\) of the classical rotation certificate vanishes
on every spectral gap, including those with \(K=0\). In the ordinary
block coordinates its constant term is \(Q(e)=4\). A contact pattern
therefore passes for every unitary if all coefficients surviving on
its coordinate subspace are nonnegative. To convert the existing
integer interpolation table, homogenize it to degree nine and
substitute \(D=1+\sum_{s=1}^{7}x_s\) for its leading coordinate.
Indeed the normalized gaps used in that table are \(2x_s/D\). All
coefficient transformations in the checker use the binomial theorem.
[Degree-nine interpolation](IsoclinicGlobalClassical.md) · [Coefficient check](SevenContactPolynomial.py)

For seven fixed contacts, the test certifies 178 of the 1,716 labelled
sets, or 12 of the 106 symmetry classes. Among subspaces supported on
at most six of the thirteen positive-gap coordinates, every restriction
containing a negative monomial contains a relabeling of one of the
following minimal supports.

| Number of axes | Labels |
| --- | --- |
| 2 | `2143,3412` |
| 3 | `2143,1423,4312` |
| 3 | `2143,4312,3421` |
| 3 | `1423,3241,4312` |
| 5 | `3142,2413,4312,3421,2341` |

A negative coefficient leaves the sign of \(Q\) open on that subspace.
The two-axis support theorem uses the stronger unitary bound on
principal masses. Three- and four-axis proofs now give support for
all spectra with at least nine maximizers.
[All two-axis cases](HoldenAxes.md) · [All four-axis cases](HoldenFourAxes.md)

Run `python -E -s -B -OO SevenContacts.py --remaining` in this directory.
Each line lists seven one-based permutations and the size of their
orbit. Use `--list` to include the twelve excluded classes. Run
`python -E -s -B -OO SevenContactPolynomial.py` to reconstruct and
check all coefficient exclusions. [Enumerator](SevenContacts.py) · [Polynomial certificate](SevenContactPolynomial.py)
