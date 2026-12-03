# Verification of the original statements

The proof commits `dd1981ceff` (the last six-axis case) and `3d8e98f3c7` (the two original types) close the four-dimensional branch in modular Lean. The two commands defining `OMA.solution` live in independent files. They elaborate against the original named propositions, each followed by the project-style root-qualified type guard. [H2](entries/RemainingH2.lean) · [Four-dimensional parent](entries/FourDimensionalParent.lean) · [Composition](FourDimensional.lean)

| Check | H2 | Four-dimensional parent |
| --- | --- | --- |
| `lake env lean` with the local proof modules | exit 0 | exit 0 |
| `#print axioms OMA.solution` | `propext, Classical.choice, Quot.sound` | `propext, Classical.choice, Quot.sound` |
| `tools/check.sh` on a copy of the modular entry at its official proof path | `rejected` at the first-import check | `rejected` at the first-import check |
| `tools/check.sh` on the first standalone candidate with 691 distinct packed polynomial tables | `rejected` at 4,869,508 bytes | `rejected` at 4,914,781 bytes |
| `tools/check.sh` after replacing the 88 ordinary signs | `rejected` at 3,643,821 bytes | `rejected` at 3,689,094 bytes |
| `tools/check.sh` after the real-limit proof and 1,014 packed tables, including indexed multipliers | `rejected` at 3,277,789 bytes | `rejected` at 3,321,264 bytes |
| `tools/check.sh` after sharing section 5 chart factors | `rejected` at 3,171,715 bytes | `rejected` at 3,215,190 bytes |
| `tools/check.sh` after sharing the five-axis boundary proofs | `rejected` at 2,998,400 bytes | `rejected` at 3,041,875 bytes |
| `tools/check.sh` with direct matching rectangles for fifteen sections | `rejected` at 2,985,549 bytes | `rejected` at 3,029,024 bytes |
| `tools/check.sh` with the 216 section tables stored as shared coefficient subtrees | `rejected` at 2,916,355 bytes | `rejected` at 2,959,830 bytes |
| `tools/check.sh` after sharing the 45 ordinary generator proofs | `rejected` at 2,854,804 bytes | `rejected` at 2,898,279 bytes |
| `tools/check.sh` with the shorter spectral proof on section 38 | `rejected` at 2,833,812 bytes | `rejected` at 2,877,287 bytes |
| `tools/check.sh` with the closed representative cover and nine shared projected costs | `rejected` at 2,724,116 bytes | `rejected` at 2,767,591 bytes |
| `tools/check.sh` after the paired Plücker proof for section 10 | `rejected` at 2,715,463 bytes | `rejected` at 2,758,938 bytes |
| `tools/check.sh` with two-base recovery on the independent section-38 baseline | `rejected` at 2,907,791 bytes | `rejected` at 2,951,266 bytes |

The source-matched audit at commit `3d8e98f3c75183cbab14a4ad39bc48ac1697f396` checks all 1,773 public declarations in the 514 modules selected by the research verifier. Their union has the same three axioms. Following only the final H2 proof terms reaches 16,151 local constants in 472 modules. Including the parent and its deeper merged reduction reaches 16,202 constants in 475 modules. Every referenced constant resolves in the source-matched build. The referenced source ranges total 9,727,565 and 9,771,325 UTF-8 bytes respectively, with LF line endings. These counts include private, automatically generated and non-theorem declarations. They measure the current source representation. [Audit script](verify.py) · [Declaration inventory](OriginalDependencies.lean)

## Reproduction

The environment uses Lean 4.33.1, formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Prepare the fixed OMA environment with the merged reductions as in the project verification guide. The first command below also checks the sibling. The second command rebuilds the research imports in an empty temporary directory before checking both entries. It may take several hours. To repeat the two entry checks in an existing matching build, pass `--checked-build PATH` to the second command. [Project verification guide](../../VERIFY.md) · [Entry verifier](OriginalEntries.py)

```sh
tools/check.sh proofs/DeterminantalConjecture.determinantal_conjecture.R1.H2.R1.H1.R1.H1.lean .oma/h1-verdict.json
python -B research/MDO4/OriginalEntries.py
```

The already merged sibling proof declares `OMA.solution`. In the entry build its proof body and statement are preserved under the fresh name `OMA.MDO4.acceptedProjectionH1`. The verifier replaces the two references in `Closure.lean` with that name. This makes the original solution name available for independent checks of H2 and the parent. The parent applies the merged reduction's `main` to this sibling and H2. [Merged reduction](https://github.com/lefttosolve2/open-math-agents/pull/44345) · [Merged sibling](https://github.com/lefttosolve2/open-math-agents/pull/48275) · [Lean composition](Closure.lean)

The original H2 proof fixes an index equivalence with `Fin 4` and chooses the preimages of `3,0,1,2` as the deleted row and ordered retained rows. This choice works for all nodes and functionals. It gives a bound for every maximizing permutation and therefore covers the original relative-face and negative-weight premises. The final finite step certifies all 103 residual rows and includes their lower-support boundaries. [Choice of rows](RankTwoSupport.lean) · [Contact growth](CurveContactGrowth.lean) · [Lower-support cover](CompactSupportCoverCertified.lean) · [All residual budgets](SixVerifiedBudgets.lean)

At `98f557b9bc23eb396761893f18b725b0db6ad26f`, the source-matched kernel checks reached 15,349 local constants in 481 modules for H2 and 15,400 in 484 for the parent. Both original types and the three-axiom bound passed. A translation-invariant matching quadric replaces the real-limit proof. Its substitution removes 93 referenced constants and 60,802 bytes of their source from each entry. [Real-limit identity](CompactRealMatchingSupport.md)

At `1261a0ae4c6466706d62cde904e2f73d56a54365`, both entry types and their three-axiom checks passed with the compact section 5 budget. H2 reaches 14,971 local constants in 456 modules and the parent reaches 15,022 in 459 modules. All references resolve. Replacing the 27 independent chart maps and 27 sign tables reduced the assembled standalone size by 106,074 bytes per target. [Section 5 proof and checks](CompactSharedCharts.md)

The shared five-axis proof at `436630bc75ab36e182bc9f592b54095f620543ac` reached 13,737 local constants in 454 modules for H2 and 13,788 in 457 for the parent. Both original types and axiom checks passed. The matching rectangle at `38fde356e9ae57efd0c60cf5e870045735100446` then settled fifteen closed six-axis sections by a common rank-two argument. At `66535f99f6847212dd446db5acea2749d024c8ea` this replaces the separate positivity checks for those sections in both full proofs. The original entry check reaches 13,626 constants in 453 modules for H2 and 13,677 in 456 for the parent, with every reference resolved and the same three axioms. [Shared five-axis signs](CompactOrdinarySigns.md) · [Matching rectangle](ContactRectangleBudget.md) · [Two closed-section cases](RectangleBudgetCover.lean)

The SHA-256 digests of the rectangle candidates are `118dbd8798dd4e26c6a58723e31ff0c94bdcae9acc038b14a2806ae1da26354e` for H2 and `2284f9a95f4e854f3f334d9d852fb90c4bcf93d8ffda7eb0d2c27fa588fa8c94` for the parent. The project checker identified the intended `OMA.solution`, step and first import in each file and stopped at the source-size gate. In the original local workspace, `python -B research/MDO4/OriginalEntries.py --checked-build ../MDO4RectangleEntryBuild` repeats the modular checks.

The complete source candidates with the shared coefficient subtrees have SHA-256 digests `2294de8c9af13669e12099f66c38955f4559be8345996fd0f9dcabfe4f67c0a9` for H2 and `6b31c024fecafad542ef5f66f144613bd8aa33592bf423ce2a1ea49cbf95323f` for the parent. To regenerate both directly from the repository, use the two commands below with a fresh build directory and a separate candidate directory. The assembler rechecks each source file against the build, audits the original declarations, reads their kernel dependencies and emits plain Lean declarations at the expected filenames. Each resulting full file reaches the project's size gate. [Source assembler](AssembleCandidate.py) · [Coefficient checks](SectionTree.md)

```sh
python -B research/MDO4/OriginalEntries.py --build ../mdo4-build
python -B research/MDO4/AssembleCandidate.py ../mdo4-build ../mdo4-candidates
```

At `756819e0d65922ad82a5744f824e48dfb16ad7f1`, H2 reaches 13,310 local constants in 454 modules and the parent reaches 13,361 in 457. The kernel resolves every dependency and accepts the two original type and axiom checks. All 216 tree expansions equal the respective original coefficient lists, with only `propext` and `Quot.sound` in the equality proofs. The candidate SHA-256 digests with the shared generator proofs are `dc9fdbb488c69f3586f281617091f7454178bbdc77f9eb9e3cb27754c63b901f` and `743cb8eb3db3d8bd928ae7b3e01ab16f4fd48a015c9f595b1238c057ed22548f` for H2 and the parent respectively. Both official verdicts give the file size as the sole pre-compilation error. [Checked generator interface](CompactCheckedGenerators.lean) · [Rectangle entry check](CompactCheckedRectangle.py)

At `e645051ed7`, replacing the section 38 discriminant, radial and height arguments removes 20,992 bytes from each assembled source. H2 reaches 13,256 local constants in 452 modules and the parent reaches 13,307 in 455. Fixed Lean checks both entries and resolves their dependencies. SHA-256 is `c802d43b3e74e96871c19a0d598b0f10352aecc97622b55937d5238214b427cd` for H2 and `e3affab6991c8c1274e3b9479b3f18ebe8de35830cb90693b4e8794973066f7d` for the parent. Both project checker verdicts stop on the size limit. [Section 38 argument](CompactTriangleDCF.md) · [Budget theorem](TwoPrincipalTriangle.lean)

The two original entries at `243916b3ef` use the common projected-cost proof for nine chambers, the products for rows 54 and 57, and three explicit five-cycle witnesses. The witnesses complete the representative cover without the previous exhaustive count of six-axis supports. The kernel resolved all 12,655 local constants in 456 modules for H2 and 12,706 in 459 for the parent. Each `OMA.solution` has its original type and the three axioms listed above. With assembler `ede2c2e972`, the source SHA-256 digests are `2d0c18c24e9c8f555a727cf0e9dcd5947402efa33eb3094b15b0a8599fb31f37` and `11cc8a4dcc0712f63705fb39a015d6d06c737e6e986c3a847e1b25165a9f2a0d`. The original checker reports `file larger than 512 KiB` for both. [Projected costs](CompactChamberProjected.md) · [Representative cover](CompactSupportCoverCertified.lean)

The section-10 paired Plücker proof at `d35aa49cd5` replaces four modules in the complete original proof, including the old root graph and its seed. The corresponding H2 and parent proof terms reach 12,608 constants in 457 modules and 12,659 in 460. The three-axiom audits pass. The standalone source sizes decrease by 8,653 bytes per target. The SHA-256 digests are `e6d1a1967967595364f2128d3bbccd6ce375fc4117c3ab06249233d066e19521` and `e20d1fe7bb964bdca3d17e87680e2a118bdcdcc64f882fc0bd8536d6160f9216`. [Discriminant and residual](PairedPrincipalBudget.md) · [Full budget dispatcher](SixVerifiedBudgets.lean)

The separate local branch `research/mdo4-h2-two-base` at `8e6e4c2ec4244760105d529f3e5c33f5b6e2c30f` connects 176 checked integer evaluations to both original entries. This includes row 88 through a polynomial identity valid in every commutative ring. The cold numerical run including its basis and recovery took 1,291.79 seconds with the common imports available. Using the same assembler and section-38 baseline, this representation increased each standalone file by 80,133 bytes. Its full H2 and parent source digests are `74b289e4d91248c032d2f149558da4246a906cccce41ffff8504e1c3c3bb348d` and `77031d495fa3b02cc53193453ce03682696ed4b44e5e4004a454114dce9b30dd`. [Integer checks](CompactSectionRows.md) · [Row 88 identity](CompactMixedThirdSquare.lean)

A separate frontend run on the 2,827,658-byte section-38 baseline reached the symbolic polynomial proofs. Some of their tactics still required list and exponent normalization after packing. These diagnostics concern the single-file translation. The modular entries use their source-matched Lean imports.

The 88 ordinary signs use shared certificates. In row 4, the small-parameter certificate uses 496 nonzero multipliers with common denominator 64, bounding packed coefficients by 27 bits. The 145 principal-factor signs check all 1,003 projective charts by exact arithmetic. [Source and kernel checks](CompactPrincipalSigns.md)

The official submission must import its designated reduction first and may then import Mathlib modules. Both modular entries import `MDO4.FourDimensional`. Each standalone candidate uses the required import and exact sparse coefficients. Each candidate pair stopped at the 512 KiB limit before compilation. The contact-growth part alone, assembled directly against the designated H2 reduction and Mathlib, compiled in 177.3 seconds as a 303,685-byte file (SHA-256 `cc13eb10fac99fa2af6cb53ed622053543a3cadde5f875509b08f0ea1b8e32c8`). Each standalone source must fit 512 KiB and compile within 30 minutes. [Import and size rules](../../tools/lint.py) · [Project checker](../../tools/check.sh)
