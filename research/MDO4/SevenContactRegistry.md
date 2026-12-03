# A two-step reduction at seven maximizing permutations

The proposed reduction keeps the actual unitary, the ordered rows and the maximizing permutation fixed. Step H1 says that a strict violation at finite spectral parameters reaches a new choice of nodes and real-linear functional with at least seven maximizing permutations. Step H2 bounds the signed mean for any such seven-contact configuration. The reduction chooses the deleted row before testing the nodes or the functional and proves the original H2 from these two statements. [Reduction source](registry/DeterminantalConjecture.determinantal_conjecture.R1.H2.R1.H1.R1.H2.R1.lean)

For H1 the four values of the real functional determine two complex coefficients. The resulting six complex parameters give the fixed chart in `ContactGrowth`. Strict excess and the reference maximum survive each application of `CurveContactGrowth.grow_below_seven`. The contact set strictly increases. At the final parameters the two coefficients determine a real functional on the original lifted vertices. [Growth proof](SevenContactGrowthStep.lean)

For H2, realize the lifted heights as real matching products of a complex matrix of rank at most two. All seven prescribed maximizers have zero gap from the reference height. A hypothetical negative expected gap then gives a strict canonical budget violation. The certified six-axis rows and their faces exclude it. The proof term for this step has no dependency on `CurveContactGrowth.grow_below_seven` or on the original `FourDimensional.remaining_H2`. [Seven-contact bound](SevenContactFiniteStep.lean) · [Full section budgets](SixVerifiedBudgets.lean)

## Local registry checks

The tests used an isolated checkout of formal-conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Lean 4.33.1, and the unmodified registry checker at `5e4a62190f817d5a05693e94978d8e48d6aeda7c`. First `tools/check.sh` checked the proposed reduction against the existing upstream reduction. For the two child checks the isolated local registry included the accepted reduction. This procedure models the prerequisite for a child submission on the public registry. The matching `tools` and `data` trees on upstream `main` at `d1e75ff7ede3` were `3e951aefba1a5adc15699d4bc3a97925da514d05` and `aec07a153dc3cad64bddac60b64af57a3fb79aff`. [Upstream checker](https://github.com/lefttosolve2/open-math-agents/blob/d1e75ff7ede375d241fc48a4e52f8e191b619ffb/tools/check.sh)

| Local registry file | UTF-8 bytes | `tools/check.sh` | SHA-256 |
| --- | ---: | --- | --- |
| Reduction to the two contact statements | 3,985 | Accepted in 52.28 s | `bc3a5be5948db1ef3547eb035ba51be99bf73ec00db0f2f76e95075bfbf612d4` |
| H1, growth to seven maximizers | 196,668 | Accepted in 114.39 s | `c91b25a17d2224489163b6fa893ace199807bfd372295c2c9f368f135c4953f5` |
| H2, the finite-budget bound | 1,882,488 | Rejected at the 524,288-byte size check | `211a7d0041f60ce864dea40bbdd0e24845fdb8732033a528d930c83943f1621c` |

The checker reports `propext`, `Classical.choice` and `Quot.sound` for the reduction and the first child. The second child has an unconditional modular proof against its exact declaration and needs a further 1,358,200 bytes of source savings to meet the standalone limit. The official proof of the first child reaches 497 project constants in 30 modules. The modular second child reaches 9,782 project constants in 390 modules. These checks address the four-dimensional branch of the conjecture.

`SevenContactSources.py` accepts an existing checked build of the two original entries. The finite source also uses the ordinary sign inventory exported for that build. Generate the files from the repository root, using separate output directories.

```sh
python research/MDO4/SevenContactSources.py --step growth --build PATH_TO_BUILD --output GROWTH_DIR
python research/MDO4/SevenContactSources.py --step finite --build PATH_TO_BUILD --ordinary PATH_TO_ORDINARY_INVENTORY --output FINITE_DIR
```

In an isolated registry checkout, put the proposed reduction under `reductions/` with its existing filename. After its check passes, put each generated file under `proofs/`. With `OMA_FC` set to the pinned formal-conjectures checkout, run the following commands locally.

```sh
id=DeterminantalConjecture.determinantal_conjecture.R1.H2.R1.H1.R1.H2.R1
tools/check.sh "reductions/$id.lean" reduction-verdict.json
tools/check.sh "proofs/$id.H1.lean" growth-verdict.json
tools/check.sh "proofs/$id.H2.lean" finite-verdict.json
```
