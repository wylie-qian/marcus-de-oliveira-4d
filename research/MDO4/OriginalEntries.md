# Verification of the original statements

The proof commits `dd1981ceff` (the last six-axis case) and `3d8e98f3c7` (the two original types) close the four-dimensional branch in modular Lean. The two commands defining `OMA.solution` live in independent files. They elaborate against the original named propositions, each followed by the project-style root-qualified type guard. [H2](entries/RemainingH2.lean) · [Four-dimensional parent](entries/FourDimensionalParent.lean) · [Composition](FourDimensional.lean)

The December 3 build using the shared catalog, the new elimination order for section 75
and the paired tests on sections 87, 88, 101 and 102 yields 2,418,315 bytes for H2 and
2,461,790 bytes for its four-dimensional parent. The two original modular entries pass
the type and axiom checks. Their proof terms respectively reach 11,979 local constants
in 467 modules and 12,030 in 470. The unmodified checker at `5e4a62190f81` returned
`lint: file larger than 512 KiB` for both files before compiling them. The H2 and parent
SHA-256 digests are `a70f026ea985313fe66d0c59af8ccf83442faddd9d5d515a56f6aa8e8c57c1ad`
and `d30f72b544436ba0e6ed55643f8ba81372b58f52316dec84a1b057cedf991dab`.
[Shared signs](RecursiveCatalog.md) · [Section 75](RecursiveCatalogOrder75.md) · [Section 87](PairedPrincipalCycle.lean) · [Section 88](PairedRow88Cycle.md) · [Source-size rule](../../tools/lint.py)

Sections 10, 63 and 87 now use the same normalized rank-two matrix and the same
section-square argument to obtain a real root. The full matrix supplies all 24 scores
to each section's paired inequality. Sharing that step removes another 5,982 bytes per
file. The current H2 and parent sources occupy 2,412,333 and 2,455,808 bytes, with
SHA-256 digests `5c7837086b2f7739e0a21584b80214f336452061d510ddbfe3c06891cff60ac7`
and `321c22c268381cbaa03b6881d74cd020c506c7593ab72b7b4ea0deee5ddcbcb4`.
Both original entries passed the type and three-axiom audit. Their proof terms reach
11,960 and 12,011 local constants. The same registry checker again stopped at its
512 KiB limit. [Shared root equation](SectionBudget.lean) · [Three applications](PairedSectionBudget.lean) · [Signed-numerator comparison](GaleSixBudget.md)

Replacing the height and radial arguments on sections 38 and 46 with their paired
inequalities saves another 74,336 bytes per original file. H2 occupies 2,337,997
bytes and the four-dimensional parent occupies 2,381,472 bytes. Their SHA-256
digests are `1ed41d564507ccd93398378690c114ed41acb5a9f40b6b1bf01780bd0529849f` and
`383866eea9cebbb2ee8486a8e374a4579bd83ffc30ae296feb8ab441e179bd11`.
Their modular proof inventories contain 11,776 and 11,827 local constants, and
each original declaration passes the three-axiom audit. The registry size check
rejects both. [Paired inequalities and their true unitary domains](GaleTwoPrincipalBudget.md) · [Original-entry dispatch](PairedTwoPrincipalSquare.lean)

The section-88 paired factor is the actual degree-two-in-each-variable sparse section
polynomial. A single exact integer comparison verifies that identity. Its paired
positivity needs only coordinates 0 and 3 to be strictly positive. On section 101
the paired positivity covers the whole nonnegative orthant. These two results let
both cases use the common normalized root without their dedicated square checks.
H2 now takes 2,315,835 bytes (SHA-256 `33a386e22d0911a7093917f9498b665688c42e24aff99059f9b95589ecaaa044`).
The parent takes 2,359,310 bytes (`344700387866cd7576dddfeac729effa6917dd780c611e8fe38f72c6bcddcad2`).
The two original modular declarations again passed with three axioms and with
11,664 and 11,715 reachable local constants. Both complete files were rejected
by the official 512 KiB preflight. [Factor identity](PairedPrincipalCrossFactor.lean) · [Covered faces](PairedCrossSectionBudget.lean)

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
| `tools/check.sh` with the paired section-63 exclusion and ordinary power notation | `rejected` at 2,701,573 bytes | `rejected` at 2,745,048 bytes |
| `tools/check.sh` after six common principal-chart signs and grouped counts | `rejected` at 2,680,948 bytes | `rejected` at 2,724,423 bytes |
| Public `tools/check.sh` at `94aed823b34a`, with distinct private aliases | `rejected` at 2,681,088 bytes | `rejected` at 2,724,563 bytes |
| Public `tools/check.sh` at `00a73c6c94dc`, with direct Bernstein signs and distinct local simplification lemmas | `rejected` at 2,681,501 bytes | `rejected` at 2,724,976 bytes |
| Public `tools/check.sh` at `fbf04ffa0be6`, with shared finite-index proofs on the 27 section-5 charts | `rejected` at 2,642,729 bytes | `rejected` at 2,686,204 bytes |
| Public `tools/check.sh` at `f5b8921bf814`, with the signed quartic generating the 216 section tables | `rejected` at 2,596,501 bytes | `rejected` at 2,639,976 bytes |
| Public `tools/check.sh` at `2c4bdabc626e`, same two standalone sources | `rejected` at 2,596,501 bytes | `rejected` at 2,639,976 bytes |
| Same checker on the chart compression experiment, with certificate replay in progress | `rejected` at 2,495,878 bytes | `rejected` at 2,539,353 bytes |
| Public `tools/check.sh` at `11e72b0b3f3c` with sixteen checked chart remainders and nine packed radial tables | `rejected` at 2,518,848 bytes | `rejected` at 2,562,323 bytes |
| `tools/check.sh` with two-base recovery on the independent section-38 baseline | `rejected` at 2,907,791 bytes | `rejected` at 2,951,266 bytes |

The source-matched audit at commit `3d8e98f3c75183cbab14a4ad39bc48ac1697f396` checks all 1,773 public declarations in the 514 modules selected by the research verifier. Their union has the same three axioms. Following only the final H2 proof terms reaches 16,151 local constants in 472 modules. Including the parent and its deeper merged reduction reaches 16,202 constants in 475 modules. Every referenced constant resolves in the source-matched build. The referenced source ranges total 9,727,565 and 9,771,325 UTF-8 bytes respectively, with LF line endings. These counts include private, automatically generated and non-theorem declarations. They measure the current source representation. [Audit script](verify.py) · [Declaration inventory](OriginalDependencies.lean)

## Reproduction

On December 3 at 05:50 UTC the Git tree at `2c4bdabc626e74474856f73e6b03d027b1ec6f34`
contained the two reductions and the merged 30,789-byte sibling. Both target
proof paths were absent, and the two exact-name open-PR searches returned zero
results. The unmodified checker accepted the sibling with the permitted axioms.
Both candidate pairs in the preceding table stopped at the size gate, before
Lean elaboration. The experimental pair has SHA-256
`6d67503c0eb8381a451a48f5c59550217d965e03e904ba0aa36cef78156d9c0e` and
`df5a92b5a7e4a6184abe2fd26871188f30362433619c01732d307f82cdfd46c2`.
[Upstream revision](https://github.com/lefttosolve2/open-math-agents/commit/2c4bdabc626e74474856f73e6b03d027b1ec6f34)

At `11e72b0b3f3c9c92fa6747298d55af665e9067a3`, the unmodified checker again
accepted the merged sibling with the three permitted axioms. Both standalone
files generated by `719dcc600ecc` stopped at the 512 KiB limit. Their SHA-256
digests are `bfeadb2263006420910eec0a05e4a02ba42c285086547d390ee82c65824fd723`
(H2) and `c1f6e3c8817c29375c5f296e37206b5b63f4061d5a19ba6a83f7b5749f322390`
(parent). Relative to the signed-quartic sources, this version saves 77,653
bytes per file. A replay of the original modular entry points at the pinned
Lean and Mathlib revisions again found only `propext`, `Classical.choice` and
`Quot.sound` and resolved all 12,255 and 12,306 reachable declarations.
[Chart certificate and generator](CompactChartRemainder.md) · [Public checker revision](https://github.com/lefttosolve2/open-math-agents/commit/11e72b0b3f3c9c92fa6747298d55af665e9067a3)

A separate standalone experiment expands the quartic vanishing argument of
`GaleCanonicalBudget`. Its H2 and parent files occupy 315,838 and 359,405
bytes. They retain three explicit hypotheses on a proposed polynomial:
continuity, a cleared identity for all matching scores, and the nonvanishing
or rank-two exclusion on strict unitary budgets. Both implications passed
pinned Lean and the three-axiom audit. Their SHA-256 digests are
`e79b00301936dec749b1241e00f356cd4ea2b3817b9522589a05f04094d2f3e9` and
`66c9707c6754bc536ed830a3f2f4b0791d279815fa977617f29a4f7e7029d8a7`.
The parent leaves 164,883 bytes to discharge its hypotheses in this
construction. The alternative local-height argument replaces them with
checks on the sections themselves. [Normalized quartic](GaleCanonicalBudget.lean) · [Local height certificates](GaleLocalHeight.md)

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

A separate run rechecked the proof terms from this build in a fresh Lean environment initially importing only the designated parent reduction and Mathlib. It replayed the deeper reduction, the reachable sibling proof and all project constants on which the two original proof terms depend. The kernel checked 12,706 requested declarations plus 20 internal companions across 459 modules in 9,816.83 seconds, exiting successfully after both original terms. The runner rejects new axiom, unsafe and partial declarations. The manifest had SHA-256 `b1f42b843b05d922d7b05bec87aac030093c38ee0052f64f699c68d9b34d3c1b`. To run this audit on a retained build, use the command below with the current audit script. [Original types and manifest generator](OriginalEntries.py) · [Lean kernel replay](audit/ReplayOriginalTerms.lean)

```sh
python -B research/MDO4/OriginalEntries.py --replay-build ../mdo4-build
```

The section-10 paired Plücker proof at `d35aa49cd5` replaces four modules in the complete original proof, including the old root graph and its seed. The corresponding H2 and parent proof terms reach 12,608 constants in 457 modules and 12,659 in 460. The three-axiom audits pass. The standalone source sizes decrease by 8,653 bytes per target. The SHA-256 digests are `e6d1a1967967595364f2128d3bbccd6ce375fc4117c3ab06249233d066e19521` and `e20d1fe7bb964bdca3d17e87680e2a118bdcdcc64f882fc0bd8536d6160f9216`. [Discriminant and residual](PairedPrincipalBudget.md) · [Full budget dispatcher](SixVerifiedBudgets.lean)

The separate local branch `research/mdo4-h2-two-base` at `8e6e4c2ec4244760105d529f3e5c33f5b6e2c30f` connects 176 checked integer evaluations to both original entries. This includes row 88 through a polynomial identity valid in every commutative ring. The cold numerical run including its basis and recovery took 1,291.79 seconds with the common imports available. Using the same assembler and section-38 baseline, this representation increased each standalone file by 80,133 bytes. Its full H2 and parent source digests are `74b289e4d91248c032d2f149558da4246a906cccce41ffff8504e1c3c3bb348d` and `77031d495fa3b02cc53193453ce03682696ed4b44e5e4004a454114dce9b30dd`. [Integer checks](CompactSectionRows.md) · [Row 88 identity](CompactMixedThirdSquare.lean)

The single-file frontend exposed dependencies on the original representation of polynomial exponents and on the order of definitions. After normalizing the decoded exponents, a fixed Lean probe checked all seven three-axis identities, all fourteen factored four-axis identities and a five-axis scalar identity in 105.97 seconds. A second probe checked the packed Bernstein identity, its strict sign, the DFF cap proof and the shared budget cost module in 56.98 seconds. The assembler now emits the slice-checking expressions after their dependencies and retains the embedding equality used by the cost proof. These probes use the emitted definitions with the required compiled imports. The paired-section-10 candidates after these changes measure 2,717,603 and 2,761,078 bytes and the project checker stops at its size gate. Their SHA-256 digests are `4d96374c3f495516876045917855fde2420fe95bd474a496198d3b426870d150` and `ed48afa228f87ac42e687d40ae0148ba74cde92d08b7439d23b7bdf6d694dd06`. Full single-file elaboration remains to be verified. [Tactic translation](standalone/proof_syntax.py) · [Definition staging](standalone/tables.py)

Section 63 now uses the paired discriminant, its square on the boundary and the uniqueness of a positive radial root. The original H2 term reaches 12,561 local constants in 458 modules and the parent reaches 12,612 in 461. Both original types and their three-axiom audits pass. With ordinary power notation, the emitted sources have SHA-256 `66f178f806580851789cb5c344421b025322a25a7abba733d908f865c3218a8f` and `22f64c7619bad4ec7fa029baeb2aceb42fc2ac9c0664a23e5d967fec16ed7808`. The unmodified project checker lists the size limit as the sole static error in both sources. [Paired boundary and radial proof](PairedSingletonBudget.md) · [Budget dispatcher](SixVerifiedBudgets.lean)

The six principal-chart rows and their two five-axis uses reduce each full source by 22,682 bytes on a common comparison build. Counting the grouped representative masks at `e2a1221ccc16` avoids forming every decoded subset in the kernel. A fresh kernel checked all 29 local declarations used by the count in 1.757 seconds. The stored types and values of these declarations match the complete build. The emitted generator values of section 41 also check against their decoded six-variable exponents in a separate 26.44-second Lean run. The combined original entry terms reach 12,255 local declarations in 456 modules and 12,306 in 459. The source digests are `0b36a15fb3a791336331763928f8ff0b82866d67d88027b26e99e1b47ea75598` and `b8a73dd123bc654249a3dcefc7b6344897a8ec53836b360ecc3334f304e56f40`. Both the pinned registry and the public checker at `7348487b2003144d31b916568e865e5c0d6fa0d8` rejected these files with the 512 KiB size error. The latter also accepted the merged sibling, whose source digest is Git blob `df6b816a1b4de3d9ce618d6593426bc1257e2b41`. [Six signs](PrincipalFiberRows.md) · [Orbit counts](ContactOrbitCover.lean) · [Packed generator identities](standalone/proof_syntax.py)

The one-file Lean frontend reached a collision between the private matrix and vector aliases of two source modules in 1,560.84 seconds. A third private alias had the same collision later in the file. The assembler at `4f1be6f74732359c2e5fa1a9a3a8ab8714ee4157` gives these three aliases distinct local names. The affected segments compiled in two fixed Lean probes. After the original entry type and dependency audits, the new H2 and parent sources have SHA-256 `2517bd70e397b663fd9a57995ce187db6010fe0f7c330274f55defa72e476d61` and `2d679ad49384a3a5cf82abc8dbb902a7710714c1f86e3508d97cffdf77767026`. The public checker at `94aed823b34acf98cf778529b38b04e32208521a` reports the source-size error on each and accepts the merged sibling. [Private aliases](standalone/source.py) · [Exact entries](entries/RemainingH2.lean)

The 88 ordinary signs use shared certificates. In row 4, the small-parameter certificate uses 496 nonzero multipliers with common denominator 64, bounding packed coefficients by 27 bits. The 145 principal-factor signs check all 1,003 projective charts by exact arithmetic. [Source and kernel checks](CompactPrincipalSigns.md)

The next full H2 frontend run reached line 24,450 in 1,613.39 seconds before exiting with errors. It reported a recursion limit in the Bernstein sign tactic and collisions between local simplification lemmas emitted twice in the same namespace. Its final output also reported the configured memory limit. At `a9ac14ccd55`, the assembler calls the checked remainder signs directly and gives each local simplification lemma a distinct name. The former theorem checked with its three usual axioms in a 55.39-second probe. The two staged chart blocks and the scopes of their simplification lemmas checked in 24.77 seconds. After the original type and axiom checks, the new source digests are `b855bb23d744e62ea10ee4c662ed186b00f27ccb10084ba53c85c9f098045764` and `83d5aef899966ddc1c169c3babb63a4747b5d4ca9298590d026418a83ace2c10`. The unmodified public checker at `00a73c6c94dc37fb3a1310bc58d81559ca7617a9` rejected both at its size gate and accepted the 30,789-byte merged sibling. [Assembler](standalone/proof_syntax.py) · [Checker](../../tools/check.sh)

Sharing the eight finite-index signs in each of the 27 section-5 charts at `8a2e8561be60` saves 38,772 bytes per original standalone candidate. Fixed Lean checked the two emitted groups of charts 0–2 and 24–26 in 159.52 and 143.04 seconds. The H2 and parent files have SHA-256 `385c8cd687a13c51307598733933efc96f65802815f1d9f00e3fcd668c25d15c` and `71fabfad0d548d947dfb276fa8db54ab82db4d13f7935824af1ebd344b8e12a5`. The unmodified public checkers at `fbf04ffa0be6058cdd2a45d71f04295585539e03` and `f87ebdc9e5082dd6127d63e0dfc9ca5434a2d398` both reject each candidate at the 512 KiB size gate and accept the merged 30,789-byte sibling with the three permitted axioms. [Chart proof generator](standalone/proof_syntax.py) · [Checker](../../tools/check.sh)

The same two candidates received the same size-only verdict at public main
`f5b8921bf814c7f3902476efd714683455b02929` on December 3. The original H2
file measured 2,642,729 bytes and the parent 2,686,204 bytes. The merged
sibling passed its kernel and axiom check. The registry tree contained
both reductions and the sibling, and neither target proof path. Exact-name
searches for open pull requests returned zero results on both target IDs.
A source-matched audit of the local modular entries again checked the two
original propositions and their three axioms, resolving all 12,255 and
12,306 reachable local constants respectively. [Original entries](FourDimensional.lean) · [Registry snapshot](https://github.com/lefttosolve2/open-math-agents/tree/f5b8921bf814c7f3902476efd714683455b02929)

The new quartic representation at `07580153ec05` reconstructs all 216
stored section tables in the kernel, including every signed coefficient
and an exact geometric cross-product at the radix point. A separate exact
rational checker at `335c38aa769` replays 77 of the 106 six-axis signs
from 71,767 data bytes and eight five-axis inputs. These counts describe
the new certificates. The size verdict above uses the complete original
proof. [Quartic certificates](GaleMatchingPolynomial.md) · [Recursive signs](RecursiveSectionSigns.md)

Replacing the 216-row coefficient tree by direct evaluation of the signed
quartic at `9653f27f528c` saves 46,228 bytes in each full source. A
separate invocation of the generator reproduced both sources byte for
byte. The H2 candidate SHA-256 is
`4f86f7793930cd2de1fab7d510a626ee64fedddbdfb692ce565edcb9e92ab65f`
and the parent SHA-256 is
`e48e20b59274ee56b94afe498654e7a0a7a15b5d6ac88a6cea80f87c4fd6021e`.
The checker at `f5b8921bf814` reports only the size error on both files
and stops before single-file Lean elaboration. [Standalone section reconstruction](GaleStandaloneSections.md)

Supplying the single explicit hypothesis `SevenContactTarget.CanonicalBudgetSupport` gives standalone conditional proofs of the original H2 and its parent from their respective designated reduction and Mathlib. They include the fixed-order contact-growth argument. The parent also includes the merged sibling and the composition. The H2 source takes 213,594 bytes, and the parent source takes 257,208 bytes. With the exact type and axiom queries appended, fixed Lean checked them in 157.33 and 156.04 seconds respectively. Each reports the same three axioms. The parent leaves 267,080 bytes for a short proof of the canonical inequality and its supporting lemmas under this construction. The unconditional proof currently supplies that inequality by the longer finite classification. [Canonical budget](SevenContactTarget.lean) · [Contact growth](CurveContactGrowth.lean) · [Composition](Closure.lean)

To reproduce the conditional checks, supply the source-matched build prepared by `OriginalEntries.py --build`. The assembler writes `ConditionalBudgetH2.lean` and `ConditionalBudgetParent.lean` and audits the implications without a research import path. A separate run of this command reproduced both files byte for byte and checked them in 166.55 and 158.45 seconds. Their SHA-256 digests are `1210d301d046358362f5c4b00262c19820c65087e69a8d43dc1126f045999006` and `4f0f7fdc280b8e5aff8e80ee1848da4c8eb4e556b6b61ff9fb17c4a01ea311c3`. Their declarations retain the explicit budget argument. [Assembler](AssembleCandidate.py) · [Dependency inventory](OriginalDependencies.lean)

```sh
python -B research/MDO4/AssembleCandidate.py --conditional-budget ../mdo4-build ../mdo4-conditional
```

The official submission must import its designated reduction first and may then import Mathlib modules. Both modular entries import `MDO4.FourDimensional`. Each standalone candidate uses the required import and exact sparse coefficients. Each candidate pair stopped at the 512 KiB limit before compilation. The contact-growth part alone, assembled directly against the designated H2 reduction and Mathlib, compiled in 177.3 seconds as a 303,685-byte file (SHA-256 `cc13eb10fac99fa2af6cb53ed622053543a3cadde5f875509b08f0ea1b8e32c8`). Each standalone source must fit 512 KiB and compile within 30 minutes. [Import and size rules](../../tools/lint.py) · [Project checker](../../tools/check.sh)

## Section-boundary and curve-parameter build

Five-axis rows 3 and 18 use restrictions of six-axis row 4. Contact growth uses the finite injective parameter returned by curve selection. The two original modular entries resolve all 10,309 and 10,360 local constants in 410 and 413 modules. Both exact type guards pass and both `OMA.solution` axiom reports contain `propext`, `Classical.choice` and `Quot.sound`. [Face transfers](CompactFiveBase.lean) · [Curve argument](CurveContactGrowth.lean)

| Original source | UTF-8 bytes | SHA-256 |
| --- | ---: | --- |
| Remaining H2 | 2,089,367 | `c521213abd68b5b603924474ad8312d392b8e92cde21e65bd45b2462c18696b2` |
| Four-dimensional parent | 2,132,842 | `256988a54aff63322bd7b474c4497741b9c629bccda02d639df323d52f9c15fa` |

The unmodified registry checker and submission client at `5e4a62190f81` stopped both of these files at the 512 KiB size check. A separate single-file diagnostic based on the preceding 2,104,294-byte H2 exposed failing proofs at the seven charts for principal-fiber row 0 under a local memory limit of 6,500 MB. Each recovered chart in that run had `sorryAx` in its axiom report. The independent certificate for the same row passed on its own. The complete standalone run in the site's time limit remains open. [Registry checks](../../tools/check.sh) · [Original H2](https://lefttosolve.com/p/DeterminantalConjecture.determinantal_conjecture.R1.H2.R1.H1.R1.H2)

## Compact certificates for sections 2 and 22

Section 22 uses the row-7 two-principal bound on its zero-coordinate face and four exact residual signs below the cap. Above the cap the positive combination has common denominator 16. This saves 26,573 source bytes per original entry. On section 2 the factor is quadratic in the last coordinate. The endpoint and vertex checks replace the small-principal branch and save a further 48,609 bytes per entry. Both savings were measured by assembling the same two original statements after each replacement. [Section 22](CompactMixedCap.md) · [Section 2](Row2Quadratic.md)

| Original source | UTF-8 bytes | Bytes above 512 KiB | SHA-256 |
| --- | ---: | ---: | --- |
| Remaining H2 | 2,014,185 | 1,489,897 | `f08eb69dd6445a9e5fb239a076a7c31e4b70649d564422a788889079b16c0ed8` |
| Four-dimensional parent | 2,057,660 | 1,533,372 | `1ac9fb216bb1ac7d0849e2300be65461d1364a4eb80fdee0b0677322e347a000` |

The build matched 522 local source modules. The original H2 and parent proof terms reached 9,980 and 10,031 declarations in 399 and 402 modules. Their type guards and three-axiom audits passed. The reference checker and `tools/oma.sh submit` stopped both files at the size check. The `tools` and `data` Git trees on upstream `main` at `d1e75ff7ede3` match those in the checked registry revision `5e4a62190f81`. [Registry revision](https://github.com/lefttosolve2/open-math-agents/tree/d1e75ff7ede375d241fc48a4e52f8e191b619ffb/tools)
