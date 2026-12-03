# Closed sections from the matching Hessian

`MatchingTangentBudget.lean` proves two closed-face exclusions for the real
parts of rank-at-most-two products. The argument uses the matching quadrics
and four brackets of one matching. It applies on the boundary of each face,
including when any of its ordinary coefficients vanish.

Let `X = Re(coordinates A)` and `Y = Im(coordinates A)`. Write `L_m` for the
integer coefficient vector of matching `m`, so its value is `L_m · (X + iY)`.
The matching quadrics give `H(X)Y = 0`. If `H(X)v = c L_m` with `c ≠ 0`,
symmetry gives `L_m · Y = 0`. When `L_m · X = 0` as well, the complex
matching product vanishes. If every edge in `m` belongs to a matching whose
real value is nonzero, all four brackets in `m` are nonzero, a contradiction.
`no_pure_matching` states this implication for any matching and any direction.

The two fixed directions use the repository's zero-based labels and the
fourteen matching coordinates in `SpectralMatching.basisIndex` order. The
normalized score vector is `M·1 − μg`, where
`g = exceptional + Σ_i x_i ordinary_i`, `μ > 0`, and `x_i ≥ 0`.

| Allowed ordinary support | Target matching | Direction `v` | Scalar `c` | Auxiliary matchings |
| --- | --- | --- | --- | --- |
| `{0,3,4,5,6,7,8,11,12}` | 0 | `(1,1,0,0,0,1,1,0,0,0,0,0,0,0)` | `M` | 1, 15 |
| `{0,3,4,5,7,10,12}` | 39 | `(0,0,0,0,0,1,1,0,0,0,1,1,0,1)` | `μ(1 + x₅)` | 4, 40 |

Lean checks the target values, the image identities on the generating
vectors, and the edge coverage by integer computation. The auxiliary real
values have fixed strict signs. In the first face, `cubic(g)` has a positive
constant term and nonnegative coefficients. The cubic equation for
`M·1 − μg` then gives `M ≠ 0`. Both `no_matching_gap` and `budgetOn_subset`
apply without any estimate on the unitary cost.

Relabeling by the 24 actions in `ContactOrbitData` gives the following
nineteen rows of `SixSectionData`, including all their subfaces.

```
47 49 51 52 53 56 60 65 67 68 73 74 83 89 90 91 92 95 97
```

The direct positive-coefficient rows disjoint from these nineteen are
`59, 64, 81, 82`. The old rectangle route covers fifteen rows. Its disjoint
positive-coefficient rows are `59, 64, 65, 81, 82, 95`. The positive-coefficient
test uses the original integer `SixSectionData.terms`, including the
strictly positive constant term.

Exhausting the 24 relabelings shows that the first mask covers exactly the
old fifteen rows. The second covers `51, 53, 65, 73, 95`, with row 53 the
only overlap. This list can be reproduced from `CompactSupportCover.data()`.

```python
from CompactSupportCover import data
from SectionTree import read_sections

actions, sections, _ = data()
for mask in ({0,3,4,5,6,7,8,11,12}, {0,3,4,5,7,10,12}):
    print([j for j, axes in enumerate(sections)
           if any({r[i] for i in axes} <= mask for r in actions)])

print([j for j, (_, terms) in enumerate(read_sections()[6])
       if terms and sum(terms[0][0]) == 0 and terms[0][1] > 0
       and all(c >= 0 for _, c in terms)])
```

The closed orthant of row 96 contains a rank-two realization. The exact
reconstruction at `(1,3,3,41/5,1,1)` on support `{3,4,5,8,9,11}` has seven
maxima and lies outside the strict unitary budget. Thus a uniform proof that
also covers row 96 must use a condition beyond rank-two realizability and
the nonnegative gap coefficients. [Exact reconstruction](HoldenThreeSingletonWitness.py)

Pinned Lean 4.33.1 compiled the module in 45.55 seconds with one thread and
the 6,500 MB memory limit. The axiom audit of `no_pure_matching`,
`no_matching_gap`, `budgetOn_subset`, and `budgetOn` reports only `propext`,
`Classical.choice`, and `Quot.sound`.

## Original entry comparison

The three isolated builds start from the same compiled source snapshot and
use the same standalone transformations. Each accepts the two original
signatures with the same three axioms, and every referenced declaration
resolves. Sizes are measured on the complete generated UTF-8 sources.

| Route | H2 bytes | Parent bytes | H2 local declarations / modules |
| --- | ---: | ---: | ---: |
| Original rectangle and sign dispatch | 2,014,185 | 2,057,660 | 9,980 / 399 |
| Nineteen matching rows and four disjoint coefficient rows | 2,015,440 | 2,058,915 | 10,020 / 398 |
| Fifteen rectangle rows and six disjoint coefficient rows | 2,013,580 | 2,057,055 | 9,969 / 399 |

The last route saves 605 bytes per original source. The nineteen-row route
removes all three old rectangle modules from the reachable declarations.
Both routes retain the common signed-numerator family for the residual
rows. The axiom checks ran on the rebuilt modular entries. The generated
single-file candidates were measured after packing.
