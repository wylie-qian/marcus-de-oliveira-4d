# Principal and singleton support in the canonical budget

The canonical budget has thirteen ordinary coordinates. Coordinates 0 through 2 describe principal two-element blocks, 3 through 6 describe diagonal singletons, and the other six describe crossed blocks. The number of positive principal coordinates determines four families. Within the family with zero positive principal coordinates, the number of positive singleton coordinates distinguishes supports with at most one, exactly two, or at least three. These partitions include coordinate hyperplanes, where a zero coefficient contributes to neither count. [Canonical budget statement](CanonicalContactRegistry.md)

The first reduction proves the original canonical inequality from its four restrictions. The proof bounds the principal count by the cardinality of the set of the three principal labels. The second reduction proves the principal-free case from its three singleton restrictions. The bound on the total number of positive coordinates stays at six throughout. Each restriction retains the rank-two matching identity, the unitary weights and the negative exceptional margin. [Principal count](registry/DeterminantalConjecture.determinantal_conjecture.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.lean) · [Singleton count](registry/DeterminantalConjecture.determinantal_conjecture.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.lean)

| Local reduction | Bytes | Official checker | SHA-256 |
| --- | ---: | --- | --- |
| Four principal counts | 7,383 | Accepted in 58.94 s | `328b52ce334eaa1a57ee160d08b0af55c5fc4b2b64acb55dc918bfd57e732b6b` |
| Three singleton ranges with zero principal count | 5,854 | Accepted in 87.44 s | `b92999bc111d2057d80249b99da2ac059f79b4d37fd0852829eee944c52a16b5` |

The unmodified checker at `5e4a62190f817d5a05693e94978d8e48d6aeda7c` used Lean 4.33.1 and formal-conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Its axiom audit accepted both reductions under `propext`, `Classical.choice` and `Quot.sound`. To reproduce the checks in a private registry checkout, put the seven-contact and canonical reductions in `reductions/` first. Then copy the two files named above to that directory and run `tools/check.sh reductions/<id>.lean verdict.json` on each, starting with the principal count. These two results check the implications. Closing their branches also requires the corresponding child proofs.

## Budget proofs on the canonical sections

The canonical reduction records the exceptional ray on permutations. The section proofs use the same ray on the 24 numbered coordinates. The equivalence in `rawGap_iff` transports the rank-two realization in both directions. A closed section controls the cost on every support contained in its six axes, including the boundary where some coordinates vanish. [Intrinsic and indexed budgets](PrincipalPairClosed.lean)

| Support condition | Certified argument |
| --- | --- |
| No principal, at most one positive singleton | The pure crossed support and a single singleton with up to five crossed coordinates reduce to the six-cycle, section 101 and five-cycle exclusions. [Sparse singleton proof](PrincipalSparseSingleton.lean) |
| No principal, exactly two positive singletons | The 24 orbit representatives map to a contact rectangle, a five-cycle or closed section 98, 99 or 100. A strict failure must therefore give a failure in one of those three sections. [Orbit completeness](PrincipalSingletonCover.lean) · [Normalization](PrincipalPairNormalize.lean) · [Section 98](PrincipalRow98Cover.lean) · [Section 99](PrincipalRow99Cover.lean) · [Section 100](PrincipalRow100Cover.lean) |
| No principal, at least three positive singletons | The 17 representatives give eight sections. A contact rectangle excludes the first four. The polynomial for section 95 has a strictly positive constant term and nonnegative remaining coefficients. [Normalization to sections 93–96](ManySingletonNormalize.lean) · [Section 95](ManySingletonPositive.lean) |
| One or two positive principals, no crossed coordinate | The support omits a principal coordinate. A canonical relabeling takes it into section 11, where the genuine two-principal cost bound proves positivity. This covers 48 supports in each case. [Section 11 and its faces](PrincipalFewNoCrossed.lean) |
| Three positive principals, no crossed coordinate | At least one diagonal singleton is absent. Each of the 15 supports lies in an orbit image of section 0. [Section 0 and its faces](PrincipalThreeNoCrossed.lean) |
| Three positive principals and three positive crossed coordinates | The size bound forces the support to consist of those six coordinates. The 20 choices of crossed triple fall into the three full-support orbits of sections 8, 9 and 10. [Exact orbit normalization](ThreePrincipalOrbit.lean) |

The low-dimensional sign certificates used by sections 98 and 99 verify their coefficient identities with the actual unitary cost inequalities. They supply the three-axis section 15 and four-axis section 37 without a general case split over all lower-dimensional sections. [Sign certificates](PrincipalClosedDonors.lean)
