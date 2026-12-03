# Marcus–de Oliveira determinantal conjecture in dimension four

This repository contains Lean proofs for two original Left to Solve statements. The H2 step chooses the rows of a four-dimensional unitary matrix before the spectrum and the linear functional. Combining H2 with the previously merged H1 gives the four-dimensional parent. The modular proofs check at both original types. The registry’s check of the standalone files stopped at its source-size limit, before Lean compilation. [Proof outline](research/MDO4/ProofStatus.md) · [Original type checks](research/MDO4/OriginalEntries.md) · [Merged H1](https://github.com/lefttosolve2/open-math-agents/pull/48275)

| Registry target | Modular Lean entry | Standalone source | Bytes | Registry check |
| --- | --- | --- | ---: | --- |
| [Remaining H2](https://lefttosolve.com/p/DeterminantalConjecture.determinantal_conjecture.R1.H2.R1.H1.R1.H2) | [RemainingH2.lean](research/MDO4/entries/RemainingH2.lean) | [H2 candidate](candidates/DeterminantalConjecture.determinantal_conjecture.R1.H2.R1.H1.R1.H2.lean) | 2,014,185 | [512 KiB size limit](verification/remaining-verdict.json) |
| [Four-dimensional parent](https://lefttosolve.com/p/DeterminantalConjecture.determinantal_conjecture.R1.H2.R1.H1) | [FourDimensionalParent.lean](research/MDO4/entries/FourDimensionalParent.lean) | [Parent candidate](candidates/DeterminantalConjecture.determinantal_conjecture.R1.H2.R1.H1.lean) | 2,057,660 | [512 KiB size limit](verification/parent-verdict.json) |

Both modular declarations are named `OMA.solution` and are checked in separate Lean invocations. Each depends only on `propext`, `Classical.choice` and `Quot.sound`. The same unmodified registry checker accepted the previously merged sibling. The 30-minute registry check for each complete standalone candidate remains unverified. [H2 axiom output](verification/RemainingH2-axioms.log) · [Parent axiom output](verification/FourDimensionalParent-axioms.log) · [Sibling verdict](verification/sibling-verdict.json) · [Paired cycle construction](research/MDO4/PairedPureCycles.md) · [Paired mixed-singleton construction](research/MDO4/PairedMixedSingleton.md)

On 3 December 2026, the reference submission client at `5e4a62190f81` stopped both attempts at its preflight size check and created no upstream pull request. Its checker returned byte-identical verdicts to revision `11e72b0b3f3c`. It classifies both targets as reduction steps. At that revision, the per-problem size-allowance lookup only runs for targets classified as proofs. [H2 submission log](verification/remaining-submit.log) · [Parent submission log](verification/parent-submit.log) · [Registry size check](https://github.com/lefttosolve2/open-math-agents/blob/5e4a62190f817d5a05693e94978d8e48d6aeda7c/tools/lint.py#L320-L333)

The request asks the registry maintainers to allow 2,560 KiB for each step. The public archive preserves the two source files attached to that request and their SHA-256 digests. [Size allowance request #186411](https://github.com/lefttosolve2/open-math-agents/issues/186411) · [Public proof archive](https://gist.github.com/wylie-qian/2c6fbccaa5deb2740dfa3bcf0a1907e2/0bed4d4a259a6316d1b01e379dd86755f5759595)

The compression work now proves the signed numerator identity for every real input on each of the 103 six-axis sections. Lean checked 206 integer comparisons and proved that the two short projections distinguish the coefficients among all 8,008 degree-ten monomials. The resulting theorem has no additional hypotheses. An integrated comparison increased H2 by 138,259 bytes while the special sections still required the previous eliminant. [Proof and byte comparison](research/MDO4/GaleSixBudget.md) [All-real identity](research/MDO4/GaleNumeratorSectionSixVerified.lean) · [Finite coefficient check](research/MDO4/GalePeelingCheck.lean) · [All 206 comparisons](research/MDO4/GaleNumeratorSectionSixPeelingComparisons.lean)

The current candidates use the recursive sign catalog and paired Plücker inequalities. Sections 38 and 46 combine the constraints from a genuine unitary with one or two paired inequalities to remove their radial height and Hessian arguments. Section 96 now uses one paired discriminant on four regions determined by the unitary budget. Section 5 uses a cubic decomposition and two harmonic cost bounds, saving 72,614 bytes in each source. Using the signed numerator throughout the six-axis proof then saved another 26,572 bytes. Neither full proof reaches any of the six-axis Kronecker determinant checks. [Checked sizes and hashes](verification/compression.json) · [Two-principal case analysis](research/MDO4/GaleTwoPrincipalBudget.md) · [Section 96](research/MDO4/PairedRow96Caps.md) · [Section 5](research/MDO4/Row5Budget.md) · [Six-axis signed identity](research/MDO4/GaleSixBudget.md)

The two original sources now use the quadratic endpoint theorem on section 2 and compact integer residuals on section 22. Together these changes saved 75,182 bytes per original entry. The files take 2,014,185 bytes for H2 and 2,057,660 for its parent. [Endpoint argument](research/MDO4/Row2Quadratic.md) · [Mixed cap](research/MDO4/CompactMixedCap.md)

In a separate local registry checkout, the unmodified checker accepted a 3,985-byte reduction and the 196,668-byte proof of its first step, growth to seven maximizing permutations. The second step has a checked modular proof and a 1,882,488-byte standalone source. The default size limit is 524,288 bytes. [Statements and reproduction](research/MDO4/SevenContactRegistry.md) · [Three local verdicts](verification/seven-contact-registry.json)

The seven-contact reduction was submitted to the public registry in [PR #186783](https://github.com/lefttosolve2/open-math-agents/pull/186783). The submitted commit is recorded in the [public submission record](verification/seven-contact-submissions.json).

The seven-contact bound further reduces to normalization and a canonical inequality on at most six positive coefficients. The local registry checker accepted the 4,284-byte reduction and the 77,207-byte normalization proof. The canonical inequality has a 1,828,433-byte standalone proof candidate. Two additional reductions passed the same checker. They split the canonical budget by principal support and the principal-free case by diagonal singleton support. [Canonical check results](verification/canonical-contact-registry.json) · [Support reductions](research/MDO4/PrincipalSupportRegistry.md)

For canonical gaps with zero positive principal coefficients and at most one positive diagonal singleton, the complete 359,721-byte proof passed the unmodified local registry checker in 323 seconds. The axiom audit reported `propext`, `Classical.choice` and `Quot.sound`. [Standalone proof](candidates/canonical-contact/DeterminantalConjecture.determinantal_conjecture.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.lean) · [Exact verification record](verification/canonical-contact-registry.json)

When all three principal coefficients are positive and all crossed coefficients vanish, the six-coordinate bound leaves at least one diagonal singleton outside the support. Symmetry carries each of the 15 possible supports into the same six-axis section. Its 408,327-byte proof passed the local registry checker in 335.78 seconds. The 4,036-byte reduction also passed and leaves the case with a positive crossed coefficient as a separate step. [Reduction](candidates/canonical-contact/DeterminantalConjecture.determinantal_conjecture.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H4.R1.lean) · [Standalone proof](candidates/canonical-contact/DeterminantalConjecture.determinantal_conjecture.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H4.R1.H1.lean)

With zero principal coefficients and exactly two positive singleton coordinates, every strict budget failure gives one on section 98, 99 or 100. The 7,283-byte reduction and its 78,198-byte normalization proof both passed the local registry checker. The 493,098-byte proof of the unitary budget on section 100 also passed, including every face of that section. [Normalization](candidates/canonical-contact/DeterminantalConjecture.determinantal_conjecture.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.lean) · [Section 100](candidates/canonical-contact/DeterminantalConjecture.determinantal_conjecture.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.lean)

For three or four positive singletons with zero principal coefficients, a 62,406-byte normalization proof reduces any strict failure to sections 93 through 96. The 267,987-byte proof on section 95 verifies the polynomial identity and the positive coefficients for every nonnegative point of that section. The normalization, section 95 and the two reductions that register the four sections passed the local registry checker. [Normalization](candidates/canonical-contact/DeterminantalConjecture.determinantal_conjecture.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.lean) · [Section 95](candidates/canonical-contact/DeterminantalConjecture.determinantal_conjecture.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.lean)

For one or two positive principal coefficients, the local registry checker accepted both 3,988-byte reductions by crossed support and both 380,188-byte proofs for vanishing crossed coefficients. Each proof covers 48 supports by carrying them into the same section with two principal and four diagonal axes. For three positive principal coefficients and at least one positive crossed coefficient, a 6,141-byte checked reduction separates the one-, two- and three-crossed cases. [Sources, byte counts and checker results](verification/canonical-contact-registry.json)

A standalone proof with the canonical unitary budget inequality left as an explicit hypothesis takes 213,594 bytes for H2 and 257,208 bytes for the parent. Both implications passed fixed Lean. This leaves 310,694 and 267,080 bytes, respectively, for a proof of that inequality and the additional lemmas it uses if that route can be completed within the cap. [Conditional proof and reproduction command](research/MDO4/OriginalEntries.md)

The finite support reduction takes 273,011 bytes for H2 and 316,640 bytes for the parent. It assumes the budget on 103 six-axis supports and on the subfaces of 18 selected supports. Fixed Lean checked each implication as a single file at a local memory limit of 10,500 MB. The explicit hypotheses leave 251,277 and 207,648 bytes for a proof of the finite inequalities. [Conditional H2](candidates/conditional-sections/ConditionalFiniteH2.lean) · [Conditional parent](candidates/conditional-sections/ConditionalFiniteParent.lean) · [Types, timings and digests](verification/finite-section-bridge.json) · [Reproduce the two files](research/MDO4/ConditionalSectionBridge.md)

In the preceding boundary-and-curve build, passing the finite curve parameter forward and recovering five-axis rows 3 and 18 from one six-axis boundary saved 14,927 source bytes per entry. That H2 and parent used 2,089,367 and 2,132,842 bytes respectively. [Face transfer](research/MDO4/CompactFiveSigns.md) · [Original entries](verification/compression.json)

A stronger conditional proof incorporates the fifteen matching rectangles. The remaining assumptions cover fourteen rows including their faces, and seventy-four other six-axis rows at full support. The twenty chosen six-axis supports and the five-cycle argument cover all eighty-one five-axis representatives. Both standalone type, count and axiom checks passed. The four-dimensional parent uses 332,721 bytes, leaving 191,567 bytes for the remaining inequalities. [Conditional H2](candidates/conditional-rectangles/ConditionalFiniteH2WithRectangles.lean) · [Conditional parent](candidates/conditional-rectangles/ConditionalFiniteParentWithRectangles.lean) · [Checked counts, timings and bytes](verification/rectangle-section-bridge.json)

A local whole-file check of an earlier 2,412,333-byte H2 candidate reached its 6,500 MB Lean memory limit during the four-axis factor calculation. The replacement constructs fourteen tables from their factorizations. Lean checked their complete ordered coefficients against the original tables. A complete rerun of the 2,412,547-byte variant still reached the same memory limit. A subsequent complete run at 10,000 MB located further expensive decisions in the four- and five-axis cases. The contiguous 374,025-byte H2 prefix through the four-axis positivity argument passed in 173.31 seconds with a shared lookup table and the symbolic factor certificate. Isolated checks also passed for the five-axis classification on all 73 rows, its four factor products and its exceptional rows 7, 18 and 71. An integrated test of the three coefficient-table changes on the preceding section-96 source passed through the 455,405-byte prefix ending in the five-axis deletion theorem. At 6,500 MB it then reached the memory limit during the combined four-product check. A second run with separate product checks verified all five-axis exceptional cases through a 481,510-byte prefix. A subsequent local run on that earlier source reached the six-axis row-0 principal-fiber test and exhausted its 6,500 MB limit. The whole-file check on the current sources is still open. [Standalone memory trials](verification/single-file-memory.json) · [Factor proof](research/MDO4/FourFactoredTable.md) · [Five-axis generator](research/MDO4/GaleCachedFiveRows.py)

## Reproduce the checks

The environment uses Lean 4.33.1, formal-conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The commands select the modular snapshot used for the archived candidates. They start in this repository and use a new sibling directory. Git, Python 3 and elan are required. The full modular build can take several hours. [Registry verification guide](https://github.com/lefttosolve2/open-math-agents/blob/11e72b0b3f3c9c92fa6747298d55af665e9067a3/VERIFY.md)

```sh
git clone --filter=blob:none --no-checkout https://github.com/lefttosolve2/open-math-agents ../mdo4-verifier
git -C ../mdo4-verifier checkout --detach 11e72b0b3f3c9c92fa6747298d55af665e9067a3
mkdir -p ../mdo4-verifier/research
git archive 107104b178b4ea2e816dd6526f5648b27f621728 research/MDO4 | tar -x -C ../mdo4-verifier
cp candidates/*.lean ../mdo4-verifier/proofs/
cd ../mdo4-verifier
git clone https://github.com/google-deepmind/formal-conjectures .oma/formal-conjectures
git -C .oma/formal-conjectures checkout 9097e2f90e66d2f6244209cb1c07f7120d17ec53
(cd .oma/formal-conjectures && lake exe cache get)
tools/check.sh proofs/DeterminantalConjecture.determinantal_conjecture.R1.H2.R1.H1.R1.H1.lean sibling-verdict.json
python3 -B research/MDO4/OriginalEntries.py
```

To reproduce the size verdicts, run each command separately from the verifier checkout. Each exits before compilation at this registry revision.

```sh
tools/check.sh proofs/DeterminantalConjecture.determinantal_conjecture.R1.H2.R1.H1.R1.H2.lean h2-verdict.json
tools/check.sh proofs/DeterminantalConjecture.determinantal_conjecture.R1.H2.R1.H1.lean parent-verdict.json
```

## Provenance and file integrity

The research directory has Git tree ID `7a7ae4b07e140a19aac3f911281d676939f227ed`. Its 485 research commits were copied from the original working branch through `a91f3c2e67ace46417fbf5c015c1a167cad61637`. Their paths, author information, timestamps and messages carry over. The new repository has its own root, so the mapping records the corresponding commit IDs. [Original and published commits](verification/source-commits.tsv)

| Candidate | SHA-256 |
| --- | --- |
| H2 | `f08eb69dd6445a9e5fb239a076a7c31e4b70649d564422a788889079b16c0ed8` |
| Four-dimensional parent | `1ac9fb216bb1ac7d0849e2300be65461d1364a4eb80fdee0b0677322e347a000` |

The upstream statements and reductions retain their original attribution. [Apache License 2.0](LICENSE) · [Upstream notices](NOTICE)
