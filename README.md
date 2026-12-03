# Marcus–de Oliveira determinantal conjecture in dimension four

This repository contains Lean proofs for two original Left to Solve statements. The H2 step chooses the rows of a four-dimensional unitary matrix before the spectrum and the linear functional. Combining H2 with the previously merged H1 gives the four-dimensional parent. The modular proofs check at both original types. The registry’s check of the standalone files stopped at its source-size limit, before Lean compilation. [Proof outline](research/MDO4/ProofStatus.md) · [Original type checks](research/MDO4/OriginalEntries.md) · [Merged H1](https://github.com/lefttosolve2/open-math-agents/pull/48275)

| Registry target | Modular Lean entry | Standalone source | Bytes | Registry check |
| --- | --- | --- | ---: | --- |
| [Remaining H2](https://lefttosolve.com/p/DeterminantalConjecture.determinantal_conjecture.R1.H2.R1.H1.R1.H2) | [RemainingH2.lean](research/MDO4/entries/RemainingH2.lean) | [H2 candidate](candidates/DeterminantalConjecture.determinantal_conjecture.R1.H2.R1.H1.R1.H2.lean) | 2,490,557 | [512 KiB size limit](verification/remaining-verdict.json) |
| [Four-dimensional parent](https://lefttosolve.com/p/DeterminantalConjecture.determinantal_conjecture.R1.H2.R1.H1) | [FourDimensionalParent.lean](research/MDO4/entries/FourDimensionalParent.lean) | [Parent candidate](candidates/DeterminantalConjecture.determinantal_conjecture.R1.H2.R1.H1.lean) | 2,534,032 | [512 KiB size limit](verification/parent-verdict.json) |

Both modular declarations are named `OMA.solution` and are checked in separate Lean invocations. Each depends only on `propext`, `Classical.choice` and `Quot.sound`. The same unmodified registry checker accepted the previously merged sibling. The 30-minute registry check for each complete standalone candidate remains unverified. [H2 axiom output](verification/RemainingH2-axioms.log) · [Parent axiom output](verification/FourDimensionalParent-axioms.log) · [Sibling verdict](verification/sibling-verdict.json) · [Paired cycle construction](research/MDO4/PairedPureCycles.md) · [Paired mixed-singleton construction](research/MDO4/PairedMixedSingleton.md)

On 3 December 2026, the reference submission client at `5e4a62190f81` stopped both attempts at its preflight size check and created no upstream pull request. Its checker returned byte-identical verdicts to revision `11e72b0b3f3c`. It classifies both targets as reduction steps. At that revision, the per-problem size-allowance lookup only runs for targets classified as proofs. [H2 submission log](verification/remaining-submit.log) · [Parent submission log](verification/parent-submit.log) · [Registry size check](https://github.com/lefttosolve2/open-math-agents/blob/5e4a62190f817d5a05693e94978d8e48d6aeda7c/tools/lint.py#L320-L333)

The request asks the registry maintainers to allow 2,560 KiB for each step. The public archive contains both candidate files and their SHA-256 digests. [Size allowance request #186411](https://github.com/lefttosolve2/open-math-agents/issues/186411) · [Public proof archive](https://gist.github.com/wylie-qian/2c6fbccaa5deb2740dfa3bcf0a1907e2/0bed4d4a259a6316d1b01e379dd86755f5759595)

The compression work now proves the signed numerator identity for every real input on each of the 103 six-axis sections. Lean checked 206 integer comparisons and proved that the two short projections distinguish the coefficients among all 8,008 degree-ten monomials. The resulting theorem has no additional hypotheses. Its effect on the complete standalone source size and checking time still requires an integrated build. [All-real identity](research/MDO4/GaleNumeratorSectionSixVerified.lean) · [Finite coefficient check](research/MDO4/GalePeelingCheck.lean) · [All 206 comparisons](research/MDO4/GaleNumeratorSectionSixPeelingComparisons.lean)

The subsequent paired proof for section 88 reduces each standalone file by a further 4,462 bytes. H2 occupies 2,486,095 bytes and the parent 2,529,570 bytes. The modular entries pass the same axiom audit and both standalone files still reach the size gate. [New candidates](candidates/row88) · [Hashes and verdicts](verification/row88.json) · [Section 88 proof](research/MDO4/PairedRow88Cycle.md)

## Reproduce the checks

The environment uses Lean 4.33.1, formal-conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The commands select the modular snapshot used for the archived candidates. They start in this repository and use a new sibling directory. Git, Python 3 and elan are required. The full modular build can take several hours. [Registry verification guide](https://github.com/lefttosolve2/open-math-agents/blob/11e72b0b3f3c9c92fa6747298d55af665e9067a3/VERIFY.md)

```sh
git clone --filter=blob:none --no-checkout https://github.com/lefttosolve2/open-math-agents ../mdo4-verifier
git -C ../mdo4-verifier checkout --detach 11e72b0b3f3c9c92fa6747298d55af665e9067a3
mkdir -p ../mdo4-verifier/research
git archive 548f5ce8a77ef2221cc00e3b53c06a33abd7dbe5 research/MDO4 | tar -x -C ../mdo4-verifier
git -C ../mdo4-verifier apply --check < verification/paired-dispatch.patch
git -C ../mdo4-verifier apply < verification/paired-dispatch.patch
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

The research directory has Git tree ID `c3970f897defbea49abb1eb8a39f550b2588ec75`. Its 447 research commits were copied from the original working branch through `924b5125934640889fe73d98fbf36470dd109d7f`. Their paths, author information, timestamps and messages carry over. The new repository has its own root, so the mapping records the corresponding commit IDs. [Original and published commits](verification/source-commits.tsv)

| Candidate | SHA-256 |
| --- | --- |
| H2 | `f1eb4d725ba526e08daabf5f40c6da278e178f500f5b8d39dbffab0bc7b6a6a7` |
| Four-dimensional parent | `3abfe9259d03cce6c6138a72eb89a86370d1a71bfb5be0ab6293e4af18729f47` |

The upstream statements and reductions retain their original attribution. [Apache License 2.0](LICENSE) · [Upstream notices](NOTICE)
