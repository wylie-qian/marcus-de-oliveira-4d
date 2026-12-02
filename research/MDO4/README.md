# Four-dimensional Marcus–de Oliveira support bounds

H2 remains open. In the fixed project environment, it is equivalent to a support test on real orthogonal matrices of order four. For each complex unitary, two real orthogonal matrices and one coefficient reproduce all 70 block masses, simultaneously for every spectrum and ordered triple. The universal test has a denominator-free form of degree eight in six skew entries and their common denominator. [Original H2](https://lefttosolve.com/p/DeterminantalConjecture.determinantal_conjecture.R1.H2.R1.H1.R1.H2) · [Four-dimensional parent](https://lefttosolve.com/p/DeterminantalConjecture.determinantal_conjecture.R1.H2.R1.H1) · [RealSupport.lean](RealSupport.lean) · [CayleySupport.lean](CayleySupport.lean)

## The reduction and its counterexample

The prior reduction gives the abstract signed weights $+1/3$ at 1342, 1423, 3214 and 4132, and $-1/3$ at 1432, in one-line notation. For $c=(-i,-1-i,-1+i,1-i)$, the height $5\Re P+\Im P-\Re Q+2\Im Q$ has maximum $4$ and signed mean $13/3$. Its four maximizers span a facet, and 1432 has height $-8$. All 70 block masses are nonnegative. The singleton $B_{24}=0$ excludes this weight at 1432 for a unitary. Both the relative-facet condition and the failed square bound are proved in Lean. The prior reduction also treats the separate family $(0,1,z,1+z)$. [PR #44345](https://github.com/lefttosolve2/open-math-agents/pull/44345) · [Certificate.lean](Certificate.lean) · [Exact reproduction](Certificate.py)

## Unitary identities

For $B_{ia}=\sum_{\sigma i=a}w_\sigma$, `rowMarginal_eq_normSq` gives $B_{ia}=|U_{ia}|^2$, and `weight_sq_le_prod_rowMarginal` gives $w_\sigma^2\le\prod_i B_{i,\sigma i}$. More generally, `blockMarginal_eq_normSq_det` identifies the mass of $\sigma I=J$ with the squared modulus of the minor on $I,J$. This classical identity is formalized for equicardinal row and column sets in any finite dimension. [Weights.lean](Weights.lean) · [PairMarginal.lean](PairMarginal.lean)

For distinct rows $i,j$, the mass assigning them to $a,b$ in that order minus the mass for the reversed assignment is $B_{ia}B_{jb}-B_{ib}B_{ja}$. Thus the unordered minor and two singleton products determine both ordered masses. [PairMarginal.lean](PairMarginal.lean)

## Two real orthogonal endpoints

Make one row of $U$ real by column phases and rotate it to the last coordinate. The remaining $3\times3$ unitary has rows $a_r+\mathrm i b_r$. Their cross products $a_r\times b_r$ sum to zero by column orthogonality. A real unit vector perpendicular to all three determines a plane on which row phases make the matrix real. Undoing the coordinate rotation gives a unitary of the form $A+zuv^T$ with real $A,u,v$ and $|z|=1$. The matrices $O_\pm=A\pm uv^T$ are orthogonal. [ThreePhase.lean](ThreePhase.lean) · [FourPhase.lean](FourPhase.lean) · [RealEndpoints.lean](RealEndpoints.lean)

Every minor of this pencil is affine in $z$. At $z=\pm1$ its two values are real, so its squared modulus is their squared values mixed with coefficients $(1\pm\Re z)/2$. All lifted means use only these block masses. This proves `exists_two_real_block_laws` and `remaining_H2_iff_real_rational_support`. The equivalence uses the original H2 with its relative-face and negative-weight hypotheses and the merged sibling H1. The same two endpoints also reproduce the full determinant for every pair of diagonal spectra by Cauchy–Binet. [PhaseMinor.lean](PhaseMinor.lean) · [LiftedBlocks.lean](LiftedBlocks.lean) · [RealSupport.lean](RealSupport.lean) · [Mathematical derivation](RealReduction.md)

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

If two nodes agree, the full support bound holds for every unitary and fixed ordered triple. The corresponding repeated-eigenvalue case of MDO was proved by Kovačec in 1994. Here a direct proof for the normalized lift labels the other two nodes by their columns. For positions $x,y$ of those columns, interchanging them changes the height by $d(x)-d(y)$ for a single-row score $d$, by multiaffinity. Its correction to the larger unordered score uses nonnegative block masses on directed cuts. [Kovačec](https://www.sciencedirect.com/science/article/pii/0024379594901074) · [Repeated.lean](Repeated.lean)

- When every $B_{ia}=1/4$, the bound gives $w_s\le1/16$. For $N(s,u)=\#\{i:s(i)=u(i)\}$, the weights $p_s=\tfrac18\sum_u(N(s,u)-2\mathbf1_{N(s,u)=1})w_u$ form a probability law with the same block masses. Exactly eight permutations have one agreement with $s$. The lifted mean agrees under $p$ and $w$ for all spectra. Lean proves `exists_law` and `unitary_support`. [Flat.lean](Flat.lean)
- If $B_{i,\delta i}=0$ for a permutation $\delta$, the atom bounds force every weight to be nonnegative. Relabeling makes the diagonal zero. A signing of $\sqrt B$ makes the nine derangements contribute positively or zero to its determinant. Hadamard's inequality yields $\sum_\sigma\sqrt{\prod_i B_{i,\sigma i}}\le1$. The weights sum to one. [ZeroDiagonal.lean](ZeroDiagonal.lean)

A single probability law for every spectrum would have to match all pair marginals, by coefficient comparison in $P,Q$ and their complements. For the rational Drury–Holden orthogonal matrix, a sum of five signed block indicators has maximum one on permutations and signed mean $2559/2401$. This obstructs that strategy for all row orders. [Coupling.py](Coupling.py) · [Drury](https://doi.org/10.1016/0024-3795(92)90296-M) · [Holden](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/holden-mi05-2026-09-13/report.tex)

An exact extreme-ray enumeration in the 14-dimensional space of block functions gives 16 singleton rays, 18 pair rays and 48 exceptional rays. A common probability law exists whenever expectation on the exceptional rays is nonnegative, by finite-dimensional separation. These are Drury's three facet types. Holden's formulas show that at most one exceptional expectation can be negative. A proposed shortcut on that region absorbs the negative center using only the seven terms that carry its common correction. At a genuine spectral facet with heights scaled by 216, the seven heights minus the center height total 1488, exceeding six times the maximum, 1440. A certificate with 31 positive integer coefficients proves the original support bound at this same facet for every unitary. [BlockCone.py](BlockCone.py) · [Holden](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/holden-mi05-2026-09-13/report.tex) · [SevenFacet.lean](SevenFacet.lean) · [SevenFacet.py](SevenFacet.py)

For a real orthogonal matrix with all entries nonzero, row and column sign changes and relabelings give three possible sign patterns. Their orbit sizes among the 174 normalized patterns are 96, 72 and 6. The numbers of negative real Leibniz coefficients are 8, 8 and 4, respectively. The verifier checks realization and forced determinant orientation with exact complementary minors. [RealSigns.py](RealSigns.py)

## The remaining step and verification

It remains to prove nonnegativity of a single explicit octic for every input. Take six integers defining a skew matrix $K$, a positive integer $d$, four distinct Gaussian rational nodes and rational functional coordinates. Set $C=dI+K$, $B=dI-K$ and $M=\max_\sigma f(V_\sigma)$. For equal-sized sets $I,J$, let $m_{I,J}$ be the determinant of $C$ after replacing its $I$-columns by the $J$-columns of $B$ in increasing order. Generalized Cramer's rule gives $m_{I,J}=\det(C)\det((C^{-1}B)[I,J])$. For a retained triple $i,j,l$, let $T_1$ consist of $\{i\},\{i,j\}$ and $T_2$ of $\{i,l\},\{i,j,l\}$. Put $f_1(z)=f(z,0)$, $f_2(z)=f(0,z)$. The required inequality is

$$
M\det(C)^2-\sum_{r=1}^{2}\sum_{I\in T_r}\sum_{|J|=|I|}
f_r\!\left(\prod_{j\in J}c_j\right)m_{I,J}^2\ \ge 0.
$$

Both the row signs and the Cayley parameters can be chosen independently of the spectrum. Some row signing of any orthogonal matrix satisfies $\det(I+O)\ne0$ since, as each row sign is chosen, the two new determinants add to twice the old one starting from $I$. Row signs preserve every real weight. Approximation in the real Cayley chart and closedness of support yield `remaining_H2_iff_real_integer_cayley_support`. The formula above has 20 squared quartic minors. Clearing the positive node and functional denominators makes it an integer inequality. `remaining_H2_iff_octic_support` proves the equivalence in Lean. `CayleyGap.py` evaluates it and independently checks all 24 retained row orders against the Leibniz formula on two spectra. The conditional parent proof is `four_of_remaining_H2`. [RealRational.lean](RealRational.lean) · [CayleyMinor.lean](CayleyMinor.lean) · [CayleySupport.lean](CayleySupport.lean) · [CayleyGap.py](CayleyGap.py) · [Closure.lean](Closure.lean) · [Merged H1](https://github.com/lefttosolve2/open-math-agents/pull/48275)

Use registry snapshot `32d75b8d71113de75efc5ee5ed782e02a2aa5b6a`, formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and Lean 4.33.1. From the repository root, the project checker audits the unchanged H1. The local verifier checks the exact certificates, compiles the Lean modules in a fresh directory and audits every public theorem. [Project verification guide](../../VERIFY.md)

```sh
tools/check.sh proofs/DeterminantalConjecture.determinantal_conjecture.R1.H2.R1.H1.R1.H1.lean .oma/h1-verdict.json
python research/MDO4/verify.py
```
