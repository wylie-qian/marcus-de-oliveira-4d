# Four-dimensional H2 proof status

The original H2 and its four-dimensional parent remain open. The
merged sibling H1 and reduction give a checked conditional proof of
the parent. The remaining support tests have either seven or eight
maximizing permutations. [Original H2](https://lefttosolve.com/p/DeterminantalConjecture.determinantal_conjecture.R1.H2.R1.H1.R1.H2) · [Conditional closure](Closure.lean)

In H2 the deleted row and the three retained rows are chosen from
\(U\) before the nodes \(c\) and the functional \(f\). The Lean
equivalence starts from the original relative-face and negative-weight
hypotheses. Using the accepted H1, it identifies the universal H2
statement with a support test for every ordered triple fixed in
advance. [Equivalence](Closure.lean) · [Real orthogonal test](RealSupport.lean)

| Statement | Verification |
| --- | --- |
| For the unitary signed Leibniz weights, \(B_{ij}=|U_{ij}|^2\), \(w_\sigma^2\le\prod_i B_{i,\sigma(i)}\), and every square block mass is the squared modulus of its minor. | Lean, in [Weights.lean](Weights.lean) and [PairMarginal.lean](PairMarginal.lean). |
| The abstract example of PR #44345 has maximum \(4\), signed mean \(13/3\), and \(B_{24}=0\). A further abstract law passes all 24 atom-square bounds and all 70 block inequalities strictly but violates an original relative facet for each row order. | Lean and exact arithmetic, in [Certificate.lean](Certificate.lean), [RelaxedOrders.lean](RelaxedOrders.lean), and [RelaxedWitness.py](RelaxedWitness.py). |
| Each unitary has a convex combination of two real orthogonal block laws that works simultaneously for all spectra and row orders. This gives a support test equivalent to the original H2. | Lean, in [RealSupport.lean](RealSupport.lean) and [Closure.lean](Closure.lean). |
| Any strict violation can be moved to contact evaluation rank at least seven for the same unitary and the same retained rows. | Written finite-fiber and limit proof in [ContactFiberSeven.md](ContactFiberSeven.md). Lean verifies parameter recovery, the rectangle kernel and its support bound in [ContactFiber.lean](ContactFiber.lean) and [SpectralBoundary.lean](SpectralBoundary.lean). |
| For every unitary and every complex rank-at-most-two score matrix, support holds if at least nine permutations attain the maximum. | Written proof with exact integer and rational certificates for all 51 four-axis classes in [HoldenFourAxes.md](HoldenFourAxes.md). A labelled eleven-contact case on the original lifted vertices is in [SpectralContact.lean](SpectralContact.lean). |
| For \(U=L(a,b,b,b)\), \(a^2+3b^2=1\), support holds for all complex spectra and all ordered triples, including the classical rotation with common-law obstruction \(79/2401\). | The HMSV Hessian theorem and exact Bernstein certificates in [IsoclinicGlobalFamily.md](IsoclinicGlobalFamily.md). The original score equations are in [SpectralMatching.lean](SpectralMatching.lean). |

## Remaining implication

For each of the **15 eight-contact and 67 seven-contact classes**,
exclude a genuine spectral gap from the strict unitary cost region
\(\sum_s x_s\,\mathbb E_U T_s<2\tau\). Here \(e\) is the canonical
exceptional ray, \(\tau=-\mathbb E_U e/2>0\), and the normalized gap
is \(e+\sum_s x_sT_s\) with strictly positive coefficients on the
specified set. The nine-contact result removes every higher-contact
case. To list the remaining representatives exactly, run
`python -E -s -B -OO research/MDO4/ContactBudgets.py --remaining`
from the repository root. The tests use the degree-nine spectral
equation and the matching equations for the imaginary scores.
[Residual tests](ContactBudgets.md) · [Principal cost bound in Lean](PrincipalBudget.lean) · [Hessian kernel exclusion](HoldenFiveCycles.md)

## Reproduction

The fixed build contains 46 modules, including the merged H1. The
public-theorem audit checks 212 declarations, with `propext`,
`Classical.choice` and `Quot.sound` as the only axioms. The project
checker accepts H1. The H2 and four-dimensional `OMA.solution`
proofs remain outstanding. [Pins and verification commands](README.md#the-remaining-step-and-verification) · [Local verifier](verify.py)
