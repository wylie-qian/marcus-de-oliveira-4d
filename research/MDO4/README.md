# Four-dimensional Marcus–de Oliveira support bounds

H2 remains open. For the spectrum from PR #44345, the proposed atom-square bounds and nonnegative block masses suffice for every support direction. Adding squared inner products of unitary rows and columns gives the full support bound on an open neighborhood of a second spectrum, for every unitary and every fixed row order. [Original H2](https://lefttosolve.com/p/DeterminantalConjecture.determinantal_conjecture.R1.H2.R1.H1.R1.H2) · [Four-dimensional parent](https://lefttosolve.com/p/DeterminantalConjecture.determinantal_conjecture.R1.H2.R1.H1)

## The reduction and its counterexample

The prior reduction gives the abstract signed weights $+1/3$ at 1342, 1423, 3214 and 4132, and $-1/3$ at 1432, in one-line notation. For $c=(-i,-1-i,-1+i,1-i)$, the height $5\Re P+\Im P-\Re Q+2\Im Q$ has maximum $4$ and signed mean $13/3$. Its four maximizers span a facet, and 1432 has height $-8$. All 70 block masses are nonnegative. The singleton $B_{24}=0$ excludes this weight at 1432 for a unitary. Both the relative-facet condition and the failed square bound are proved in Lean. The prior reduction also treats the separate family $(0,1,z,1+z)$. [PR #44345](https://github.com/lefttosolve2/open-math-agents/pull/44345) · [Certificate.lean](Certificate.lean) · [Exact reproduction](Certificate.py)

## Unitary identities

For $B_{ia}=\sum_{\sigma i=a}w_\sigma$, `rowMarginal_eq_normSq` gives $B_{ia}=|U_{ia}|^2$, and `weight_sq_le_prod_rowMarginal` gives $w_\sigma^2\le\prod_i B_{i,\sigma i}$. More generally, `blockMarginal_eq_normSq_det` identifies the mass of $\sigma I=J$ with the squared modulus of the minor on $I,J$. This classical identity is formalized for equicardinal row and column sets in any finite dimension. [Weights.lean](Weights.lean) · [PairMarginal.lean](PairMarginal.lean)

Write $C_{ij,ab}$ for the two-row, two-column block mass. For real $t_a$ the following is a squared modulus, also after interchanging rows and columns. [Gram.lean](Gram.lean)

$$
\Big(\sum_a t_a B_{ia}\Big)\Big(\sum_b t_b B_{jb}\Big)
-\sum_{a<b}t_at_b C_{ij,ab}
=\Big|\sum_a t_a U_{ia}\overline{U_{ja}}\Big|^2 .
$$

Splitting $\prod_i B_{i,\sigma i}$ into products $X,Y$ of two entries each gives $m^2X+n^2Y\pm 2mnw_\sigma\ge0$. The scalar inequality is `term_bound_amgm`. [ZeroDiagonal.lean](ZeroDiagonal.lean)

## Exact support certificates

| Spectrum | Facets certified | Generators used |
| --- | ---: | --- |
| $(-i,-1-i,-1+i,1-i)$ | 41 | 38 use singleton and pair masses. The other three have separate Gram and atom-bound certificates. |
| $(-10+10i,5+8i,-2-8i,-5+2i)/10$ | 68 | 56 use singleton and pair masses. The other twelve combine Gram and atom bounds. |

For the first spectrum the three exceptional upper normals, in $(\Re P,\Im P,\Re Q,\Im Q)$ coordinates, are $(5,1,-1,2)$, $(7,-1,0,2)$ and $(10,0,-1,3)$, with heights $4,6,8$. The first has an additional Lean proof `signed_score_le`. The verifier enumerates the facets from all affinely independent quadruples of vertices. After multiplying linear terms by the total mass, each claimed identity is a homogeneous quadratic in the 24 signed weights. Its values on $2e_s$ and $e_s+e_r$ determine every coefficient. This gives 33,600 integer checks, including the independent decompositions. Row relabeling yields the result for any ordered triple. [Integer verifier](FacetCertificate.py) · [First spectrum](facets.json) · [Atom-bound certificates](term-bounds.json) · [Second spectrum](rational-facets.json) · [Lean proof](FacetBound.lean) · [Lean data](FacetBoundData.lean)

At the second spectrum a rational linear functional on quadratic polynomials is nonnegative on every block mass times total mass, product of singleton masses, and atom-bound generator for arbitrary real $m,n$. Its value on one supported facet gap is $-9067557569/40000$. The first moments violate ten actual atom bounds. This separates the certificate cone and leaves open the sufficiency of the underlying nonlinear constraints. [TermCone.py](TermCone.py) · [Integer data](term-cone.json)

**An open set of spectra.** At the second spectrum each facet has exactly four independent contacts. Its cofactor normal can be scaled continuously to agree with the recorded normal at the base point. The other vertices have strict gaps. Any sequence of new facets approaching the base would, after a subsequence, have the same four indices and a limiting supporting normal. The four indices then determine an existing base facet.

For each facet let $A$ span its positively weighted generators, $K$ the homogenized block masses, and $E$ evaluation at its four contacts. The exact ranks give $K\cap\ker E\subseteq A$. Every perturbed facet gap belongs to this intersection since $P,Q$ expand into singleton, pair and complementary singleton block functions. A linear right inverse on $A$ expresses small changes in the gap as small changes in its positive coefficients. All 68 certificates thus hold on a common open neighborhood, which can be chosen to exclude parallelograms. The neighborhood proof uses eleven additional exact decompositions. [Rank and contact checks](Neighborhood.py) · [Supplemental certificates](neighborhood.json) · [Lean stability lemma](Neighborhood.lean)

## Repeated nodes and two classes of matrices

If two nodes agree, the full support bound holds for every unitary and fixed ordered triple. Label the other two nodes by their columns. For positions $x,y$ of those columns, interchanging them changes the height by $d(x)-d(y)$ for a single-row score $d$, by multiaffinity. The larger of the two heights depends only on the unordered positions. Its signed mean is bounded using pair masses. The correction to the original mean is nonnegative since each directed cut is a sum of nonnegative block masses. Lean proves `support_of_repeated_nodes` for arbitrary complex node values. [Repeated.lean](Repeated.lean)

- When every $B_{ia}=1/4$, the bound gives $w_s\le1/16$. For $N(s,u)=\#\{i:s(i)=u(i)\}$, the weights $p_s=\tfrac18\sum_u(N(s,u)-2\mathbf1_{N(s,u)=1})w_u$ form a probability law with the same block masses. Exactly eight permutations have one agreement with $s$. The lifted mean agrees under $p$ and $w$ for all spectra. Lean proves `exists_law` and `unitary_support`. [Flat.lean](Flat.lean)
- If $B_{i,\delta i}=0$ for a permutation $\delta$, the atom bounds force every weight to be nonnegative. Relabeling makes the diagonal zero. A signing of $\sqrt B$ makes the nine derangements contribute positively or zero to its determinant. Hadamard's inequality yields $\sum_\sigma\sqrt{\prod_i B_{i,\sigma i}}\le1$. The weights sum to one. [ZeroDiagonal.lean](ZeroDiagonal.lean)

A single probability law for every spectrum would have to match all pair marginals, by coefficient comparison in $P,Q$ and their complements. For the rational Drury–Holden orthogonal matrix, a sum of five signed block indicators has maximum one on permutations and signed mean $2559/2401$. This obstructs that strategy for all row orders. [Coupling.py](Coupling.py) · [Drury](https://doi.org/10.1016/0024-3795(92)90296-M) · [Holden](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/holden-mi05-2026-09-13/report.tex)

## The remaining step and verification

The outstanding implication is support for an arbitrary unitary, four **distinct Gaussian rational nodes** and rational functional coordinates. The finite union of closed support inequalities extends rational tests to real data. With the merged H1, `remaining_H2_iff_rational_support` proves that this test on every fixed ordered triple is equivalent to the original existential-row H2, and `remaining_H2_iff_four` gives its equivalence to the four-dimensional parent. The general positive-certificate interface is `lifted_facet_bound_of_certificate`. [DenseNodes.lean](DenseNodes.lean) · [Closure.lean](Closure.lean) · [FacetBound.lean](FacetBound.lean) · [Merged H1](https://github.com/lefttosolve2/open-math-agents/pull/48275)

Use registry snapshot `32d75b8d71113de75efc5ee5ed782e02a2aa5b6a`, formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and Lean 4.33.1. From the repository root, the project checker audits the unchanged H1. The local verifier checks the exact certificates, compiles the Lean modules in a fresh directory and audits every public theorem. [Project verification guide](../../VERIFY.md)

```sh
tools/check.sh proofs/DeterminantalConjecture.determinantal_conjecture.R1.H2.R1.H1.R1.H1.lean .oma/h1-verdict.json
python research/MDO4/verify.py
```
