# The seven-contact normalization reduction

This reduction splits the signed mean bound for seven maximizing permutations into a normalization step and a canonical budget bound. A strict failure gives a nonnegative gap with seven zeros and negative expectation. The two complex coefficients of the real-linear functional realize the heights as real permutation products of a complex matrix of rank at most two. Row and column relabeling gives the fixed exceptional vector, a positive scale, and at most six positive ordinary block coefficients. The transformed unitary weights give a strict violation of the canonical budget. The registry reduction then applies its second hypothesis to contradict the strict violation. [Registry reduction](registry/DeterminantalConjecture.determinantal_conjecture.R1.H2.R1.H1.R1.H2.R1.H2.R1.lean) · [Normalization proof](CanonicalContactNormalization.lean)

`from_budget` identifies the registry's permutation sums with the canonical budget in the section proofs. Instantiating it with `CompactSupportCoverCertified.canonical_of_rows SixVerifiedBudgets.budgetOn_all` proves the second child at its exact registry type. [Section budget](CompactSupportCoverCertified.lean) · [Verified six-axis rows](SixVerifiedBudgets.lean)

| File | UTF-8 bytes | Local registry check | SHA-256 |
| --- | ---: | --- | --- |
| Canonical reduction | 4,284 | Accepted in 76.66 s | `5a442151766255b4b0c03088ae551ef5c223bb7100cb22d54fcfb54144810d19` |
| H1, normalization | 77,207 | Accepted in 144.52 s | `8c83815d816f745fef6977df6f46e82f7d2367fd33038b86ae4d78b54a37b5ab` |
| H2, budget | 1,828,433 | Rejected at the 524,288-byte size check | `38d02e87dd22c8bebff9c97361c0e3405214c042a530e0d2ef7d00e5d32c0e77` |

The two accepted files and the exact modular H2 proof use `propext`, `Classical.choice` and `Quot.sound`. The normalization proof reaches 340 project constants in 22 modules. Its proof term uses the contact realization and canonical block decomposition directly. The budget proof reaches 9,583 project constants in 380 modules. Its standalone source exceeds the registry limit by 1,304,145 bytes.

## Reproduction

Use Lean 4.33.1, formal-conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and the registry checker at `5e4a62190f817d5a05693e94978d8e48d6aeda7c`. In a private registry checkout, install the seven-contact parent reduction under `reductions/` and check the canonical reduction there with `tools/check.sh`. The checker stages the prerequisites in the pinned `OMA_FC` checkout. [Parent reduction](SevenContactRegistry.md)

Use a source-matched build of the original entries and its ordinary sign inventory. From this repository root, run the generator with `OMA_FC` set to the same private formal-conjectures checkout.

```sh
python research/MDO4/CanonicalContactSources.py --build "$CHECKED" --output "$OUTPUT"
python research/MDO4/CanonicalContactSources.py --step budget --build "$CHECKED" \
  --output "$OUTPUT" --ordinary "$ORDINARY"
```

Copy the generated children to `proofs/` in the private registry, leaving the checked reduction in `reductions/`. From the registry root, check the three files with the unmodified checker.

```sh
id=DeterminantalConjecture.determinantal_conjecture.R1.H2.R1.H1.R1.H2.R1.H2.R1
tools/check.sh "reductions/$id.lean" canonical-reduction-verdict.json
tools/check.sh "proofs/$id.H1.lean" canonical-normalize-verdict.json
tools/check.sh "proofs/$id.H2.lean" canonical-budget-verdict.json
```
