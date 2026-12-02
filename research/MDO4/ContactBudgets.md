# The unresolved support tests with seven or eight maximizers

Fix the canonical exceptional ray \(e\) and the thirteen ordinary block
indicators \(T_s\) in the order given by `CONTACTS`. In the closed
rank-two model the remaining implication is

\[
 \sum_{s\in I} x_s\,\mathbb E_U T_s < 2\tau,\quad
 \tau=-\mathbb E_U e/2>0,\quad x_s>0
 \quad\Longrightarrow\quad
 e+\sum_{s\in I}x_s T_s\text{ cannot be a spectral gap}.
\]

A spectral gap means a positive multiple of the maximum minus the
real permutation products of a complex matrix of rank at most two.
The choice of \(U\) and of the original retained row order stays fixed
in the contact-increasing argument. Transposition and relabeling are
used on the joint pair of matrices only after passing to the closed
rank-two model. [Finite-chart reduction](ContactFiberSeven.md) · [Exceptional coordinates](HoldenTriples.md)

All contacts of a violating gap lie among the thirteen zeros of \(e\).
There \(T_s\) is the indicator of the \(s\)-coordinate. The other
permutations have positive gaps. At least seven contacts suffice to
test support. All cases with nine or more contacts satisfy support,
so exactly five or six coefficients \(x_s\) are positive in the
remaining tests. The symmetry group of order 24 gives respectively
81 and 106 classes of these sets \(I\). Each set is a support of
**strictly positive** coefficients. Its boundary is covered by sets
of smaller size. [Nine or more contacts](HoldenFourAxes.md) · [Group action](SevenContacts.md)

## Tests for a fixed support

The homogeneous degree-nine polynomial \(Q\) vanishes on spectral
gaps and \(Q(e)=4\). For a fixed \(U\) with \(\tau>0\), the strict cost
region is convex and contains the origin. Setting coefficients to zero
stays in the region because all block masses are nonnegative.
On any coordinate subspace where \(Q>0\) has been established, each
factor of \(Q\) positive at the origin stays positive throughout this
region. [Spectral equation](HoldenAxes.md)

The first test checks every coefficient of the restricted \(Q\) for
nonnegativity. For a principal axis \(i\), the genuine unitary bounds
\(p_i p_j\ge\tau^2\) on the principal block masses imply
\(x_i\sum_{j\ne i}x_j<1\), where the sum runs over the other
principal axes. Indeed the cost is at least
\(p_i x_i+(\tau^2/p_i)\sum_{j\ne i}x_j\).
For \(x_i>0\), substitute
\(x_j=t_j/[x_i(1+\sum_k t_k)]\) for each of these other axes. Each
positive point satisfying the bound is obtained by taking
\(t_j=x_ix_j/(1-x_i\sum_k x_k)\). After clearing denominators,
nonnegative coefficients and a positive coefficient on \(x_i^9\)
give strict positivity. The Lean result
`unitary_principal_star_budget` proves the cost implication for any
choice of the principal indices, allowing either other coefficient
to vanish. [Lean inequality](PrincipalBudget.lean) · [Coefficient transformation](HoldenFourAxes.py)

For another test, regard a factor as \(F(x,y)=\sum_{j\ge0}F_j(y)x^j\).
For each \(j>0\) the checker seeks a rational \(r_j\ge0\) such that
every coefficient of \(F_j-r_jF_0\) is nonnegative. Each positive
coefficient of \(F_0\) gives an upper bound for \(r_j\) and each negative
coefficient gives a lower bound. A zero coefficient requires the
corresponding entry in \(F_j\) to be nonnegative. If the coordinate
deletion is already certified, then

\[
 F(x,y)\ge (1+\textstyle\sum_{j>0}r_jx^j)F_0(y)>0 .
\]

Each factor may use a different deletion. The short recorded divisors
have constant term one. The checker divides the interpolated integer
polynomial exactly and tests its remaining quotient as well.
[Factor data](contact-factors.json) · [Enumeration and exact arithmetic](ContactBudgets.py)

| Positive axes | Classes | Nonnegative coefficients | Principal substitution | Deletion | Factored deletion | Still open at this stage |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 5 | 81 | 25 | 10 | 5 | 11 | 30 |
| 6 | 106 | 12 | 6 | 0 | 12 | 76 |

Fourteen further five-axis classes and nine further six-axis classes
pass by exact positive combinations of factors from proper subspaces.
In total, 65 of the 81 five-axis classes and 39 of the 106 six-axis
classes have \(Q>0\) on the strict unitary cost region. In the class
of five four-cycle axes the Hessian kernel has a negative definite
quadratic form at every candidate with \(Q=0\), which excludes the
imaginary part of a genuine score. This leaves **15 eight-contact
and 67 seven-contact classes**. [Positive subspace certificates](HoldenSubface.md) · [Five four-cycle axes](HoldenFiveCycles.md)

Newton interpolation fixes the full polynomial at the start of the
calculation. All coefficient comparisons, substitutions and
divisions use integer or rational arithmetic. In the research
directory, run `python -E -s -B -OO ContactBudgets.py --remaining`.
Each output row gives the number of maximizers and the one-based
permutation labels of the positive axes. [Full interpolation](IsoclinicGlobalClassical.md)
