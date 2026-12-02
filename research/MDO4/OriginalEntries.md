# Verification of the original statements

The proof commits `dd1981ceff` (the last six-axis case) and `3d8e98f3c7` (the two original types) close the four-dimensional branch in modular Lean. The two commands defining `OMA.solution` live in independent files. They elaborate against the original named propositions, each followed by the project-style root-qualified type guard. [H2](entries/RemainingH2.lean) · [Four-dimensional parent](entries/FourDimensionalParent.lean) · [Composition](FourDimensional.lean)

| Check | H2 | Four-dimensional parent |
| --- | --- | --- |
| `lake env lean` with the local proof modules | exit 0 | exit 0 |
| `#print axioms OMA.solution` | `propext, Classical.choice, Quot.sound` | `propext, Classical.choice, Quot.sound` |
| `tools/check.sh` on a copy of the modular entry at its official proof path | `rejected` at the first-import check | `rejected` at the first-import check |
| `tools/check.sh` on the standalone candidate with 691 distinct packed polynomial tables | `rejected` at the 512 KiB limit (4,869,508 bytes) | `rejected` at the 512 KiB limit (4,914,781 bytes) |

The source-matched audit at commit `3d8e98f3c75183cbab14a4ad39bc48ac1697f396` checks all 1,773 public declarations in the 514 modules selected by the research verifier. Their union has the same three axioms. Following only the final H2 proof terms reaches 16,151 local constants in 472 modules. Including the parent and its deeper merged reduction reaches 16,202 constants in 475 modules. Every referenced constant resolves in the source-matched build. The referenced source ranges total 9,727,565 and 9,771,325 UTF-8 bytes respectively, with LF line endings. These counts include private, automatically generated and non-theorem declarations. They measure the current source representation. [Audit script](verify.py) · [Declaration inventory](OriginalDependencies.lean)

## Reproduction

The environment uses Lean 4.33.1, formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Prepare the fixed OMA environment with the merged reductions as in the project verification guide. The first command below also checks the sibling. The second command rebuilds the research imports in an empty temporary directory before checking both entries. It may take several hours. To repeat the two entry checks in an existing matching build, pass `--checked-build PATH` to the second command. [Project verification guide](../../VERIFY.md) · [Entry verifier](OriginalEntries.py)

```sh
tools/check.sh proofs/DeterminantalConjecture.determinantal_conjecture.R1.H2.R1.H1.R1.H1.lean .oma/h1-verdict.json
python -B research/MDO4/OriginalEntries.py
```

The already merged sibling proof declares `OMA.solution`. In the entry build its proof body and statement are preserved under the fresh name `OMA.MDO4.acceptedProjectionH1`. The verifier replaces the two references in `Closure.lean` with that name. This makes the original solution name available for independent checks of H2 and the parent. The parent applies the merged reduction's `main` to this sibling and H2. [Merged reduction](https://github.com/lefttosolve2/open-math-agents/pull/44345) · [Merged sibling](https://github.com/lefttosolve2/open-math-agents/pull/48275) · [Lean composition](Closure.lean)

The original H2 proof fixes an index equivalence with `Fin 4` and chooses the preimages of `3,0,1,2` as the deleted row and ordered retained rows. This choice works for all nodes and functionals. It gives a bound for every maximizing permutation and therefore covers the original relative-face and negative-weight premises. The final finite step certifies all 103 residual rows and includes their lower-support boundaries. [Choice of rows](RankTwoSupport.lean) · [Contact growth](CurveContactGrowth.lean) · [Lower-support cover](CompactSupportCoverCertified.lean) · [All residual budgets](SixVerifiedBudgets.lean)

The 145 principal-factor signs have a smaller source representation, which checks all 1,003 projective charts by exact arithmetic. [Source and kernel checks](CompactPrincipalSigns.md)

The official submission must import its designated reduction first and may then import Mathlib modules. Both modular entries import `MDO4.FourDimensional`. The two standalone candidates use the required import and exact sparse coefficients. Their only lint error was file size. The checker stopped before compilation in all four runs. The contact-growth part alone, assembled directly against the designated H2 reduction and Mathlib, compiled in 177.3 seconds as a 303,685-byte file (SHA-256 `cc13eb10fac99fa2af6cb53ed622053543a3cadde5f875509b08f0ea1b8e32c8`). Each standalone source must fit 512 KiB and compile within 30 minutes. [Import and size rules](../../tools/lint.py) · [Project checker](../../tools/check.sh)
