# Using the signed numerator in the original four-dimensional proof

The rank-two numerator identity holds for every real vector on each of the 103 six-axis sections. If a genuine normalized rank-two gap has those coordinates, its numerator vanishes. The selected matching has strictly negative value on the entire nonnegative orthant, so the section polynomial itself vanishes. This includes faces and points where the quadratic height vanishes. [All-section identity](GaleNumeratorSectionSixVerified.lean) · [Rank-two vanishing and the selected matching](GaleNumeratorBudget.lean)

`GaleSixBudget.budgetOn_closed` combines that root equation with a strictly positive section polynomial under the true unitary cost. Interior positivity suffices on an exact six-element support via `budgetOn_interior`. The two theorems preserve the fixed unitary through the cost calculation. [Closed and open supports](GaleSixBudget.lean)

On sections 10 and 63 a root alone gives less information than the actual lift. Theorem `GaleNumeratorBudget.budgetOn_of_excluded` scales one row of the matrix by the reciprocal of the exceptional coefficient. Its rank is still at most two and all 24 permutation products now have the normalized scores with the same height. The paired inequalities for those products exclude the root under the true unitary budget. The section-10 argument includes every supported face. Section 63 uses strict positivity of all six coordinates. [Shared normalization](GaleNumeratorBudget.lean) · [Both spectral budgets](GalePairedSectionBudget.lean) · [Principal pairing](PairedPrincipalBudget.lean) · [Two-singleton pairing](PairedSingletonBudget.lean)

| Modular original-entry build | H2 source bytes | Four-dimensional parent source bytes |
| --- | ---: | ---: |
| Paired cases 88, 101, 102 with the earlier ordinary signs | 2,480,319 | 2,523,794 |
| Same input with the signed identity used for the closed and positive-interior cases | 2,618,578 | 2,662,053 |
| Shared recursive catalog and those three paired cases | 2,451,063 | 2,494,538 |
| Shared recursive catalog with the signed identity also supplying the roots on 10 and 63 | 2,578,065 | 2,621,540 |

Both signed variants elaborate at the original H2 and parent types. Both axiom queries give `propext`, `Classical.choice` and `Quot.sound`. The second signed variant reaches 13,380 and 13,431 local constants. Its H2 and parent SHA-256 digests are `e60b540a3d0b9da8d7376531caa9e1819cf0445967845d1b3315456ddddb8032` and `e5ea60518231363213158657781b324335cc8321072f9eacce86298e16689ad3`. The first signed variant increased H2 by 138,259 bytes over its matched input. The remaining specialized cases still bring the older eliminant into both signed builds. Single-file elaboration and checking time at the registry remain open. [Standalone generation](GaleStandaloneSections.py) · [Original entries and the submitted size checks](OriginalEntries.md)

## Using the signed identity throughout the six-axis proof

The closed sections now use `GaleSixBudget.budgetOn_closed`. The six exceptional interior signs use `budgetOn_interior`. The paired sections use the same signed root for all 24 normalized matching scores, including the permuted points on section 96. The two-principal, three-singleton and crossed sections keep their own unitary inequalities. [Closed sections](RectangleBudgetCover.lean) · [Paired roots](PairedSectionBudget.lean) · [Original dispatch](SixVerifiedBudgets.lean)

Relative to the complete section-5 cubic proof, this removes the remaining calls to the six-axis determinant certificates. The H2 inventory contains 10,337 local constants in 411 modules. Its parent contains 10,388 in 414 modules. Each inventory contains zero constants from `SixKronecker*`, `SpectralEliminant*` and `ExactDeterminant*`. The H2 source fell from 2,130,866 to 2,104,294 bytes. The parent fell from 2,174,341 to 2,147,769 bytes. The resulting SHA-256 digests are `30a044246e02b076d1e0906d1e593d90719ee09f133743ddde9d03561acf2214` and `49c41c5ef2b55dbb406fc45b326585521807a9f318495378481b0ec9d0dd034c`. The exact modular H2 and parent declarations each use only `propext`, `Classical.choice` and `Quot.sound`. Registry check `5e4a62190f81` stopped at the 512 KiB guard for both files. [Section 5](Row5Budget.md) · [Finite conditional original entries](ConditionalSectionBridge.md)
