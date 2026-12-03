# Principal and singleton support in the canonical budget

The canonical budget has thirteen ordinary coordinates. Coordinates 0 through 2 describe principal two-element blocks, 3 through 6 describe diagonal singletons, and the other six describe crossed blocks. The number of positive principal coordinates determines four families. Within the family with zero positive principal coordinates, the number of positive singleton coordinates distinguishes supports with at most one, exactly two, or at least three. These partitions include coordinate hyperplanes, where a zero coefficient contributes to neither count. [Canonical budget statement](CanonicalContactRegistry.md)

The first reduction proves the original canonical inequality from its four restrictions. The proof bounds the principal count by the cardinality of the set of the three principal labels. The second reduction proves the principal-free case from its three singleton restrictions. The bound on the total number of positive coordinates stays at six throughout. Each restriction retains the rank-two matching identity, the unitary weights and the negative exceptional margin. [Principal count](registry/DeterminantalConjecture.determinantal_conjecture.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.lean) · [Singleton count](registry/DeterminantalConjecture.determinantal_conjecture.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.lean)

| Local reduction | Bytes | Official checker | SHA-256 |
| --- | ---: | --- | --- |
| Four principal counts | 7,383 | Accepted in 58.94 s | `328b52ce334eaa1a57ee160d08b0af55c5fc4b2b64acb55dc918bfd57e732b6b` |
| Three singleton ranges with zero principal count | 5,854 | Accepted in 87.44 s | `b92999bc111d2057d80249b99da2ac059f79b4d37fd0852829eee944c52a16b5` |

The unmodified checker at `5e4a62190f817d5a05693e94978d8e48d6aeda7c` used Lean 4.33.1 and formal-conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Its axiom audit accepted both reductions under `propext`, `Classical.choice` and `Quot.sound`. To reproduce the checks in a private registry checkout, put the seven-contact and canonical reductions in `reductions/` first. Then copy the two files named above to that directory and run `tools/check.sh reductions/<id>.lean verdict.json` on each, starting with the principal count. These two results check the implications. Closing their branches also requires the corresponding child proofs.
