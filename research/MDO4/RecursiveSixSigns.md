# Seed-free recursive signs in the ordinary dispatcher

The recursive program proves ordinary rows
`13, 15, 19, 20, 23, 25, 27, 30, 31, 39, 51, 66, 73, 99`
under their genuine unitary budgets. It certifies strict positivity
on the entire nonnegative coefficient orthant within those budgets.
The entry `RecursiveSixSigns.evaluate_pos` dispatches those fourteen
rows. The generator can substitute them into the full ordinary
dispatcher while preserving its public case set and theorem type.
[Six-axis entry](RecursiveSixSigns.lean) · [Ordinary dispatcher](RectangleRemainderSigns.lean)

The eight five-axis inputs are rows `9, 10, 12, 14, 20, 31, 39, 69`.
Their signs are proved inside the same program. Their dependencies
are four-axis rows `6, 17, 21, 37, 38` and three-axis rows
`1, 2, 3, 8, 15`, also checked there. The proofs use the existing
coefficient tables and the two-principal, DCF and CCF cost lemmas.
The sign computation uses no external five-axis seed.
[Complete lower graph](RecursiveSectionLower.lean) · [Checked costs](CompactCheckedGenerators.lean)

For each row the data give its small initial factors and a sign recipe.
When a factor needs its own sign proof, the last factor is recovered by
dividing the packed section value by the product of the packed initial
factors. A sparse coefficient check certifies the entire product.
A lower signed section supplies a donor divisor by selecting a product
of its reconstructed factors. A second exact product check and the
positive constant of the divisor transfer the lower sign along each
budget ray. Every physical embedding is checked against the stabilizer
action.

The cone check subtracts weighted, relabeled donors and cost polynomials
from a positive integer multiple of the target. It expands the
expression, merges identical monomials, and verifies the sign of every
remaining coefficient. A positive constant or a strict donor with
positive weight at the origin ensures a strict sign on the full budget,
including when coordinates vanish. If the initial factors all have
nonnegative coefficients, their product is absorbed into the weights
and the target is the entire section. Row `25` uses a separate
principal-budget check for one initial factor before taking the product.
[Reconstruction and soundness](RecursiveSectionProgram.lean) · [Sparse remainder check](RecursiveSparseSigns.lean)

The Lean source tables can be reproduced from the recorded rational
certificates with the Python standard library.

```sh
python -E -s -S -B -OO RecursiveSectionPrograms.py . --check
```

The fixed Lean build checked the fourteen substitutions in isolation and
rechecked both original `OMA.solution` declarations through the edited
dispatcher. Their only axioms are `propext`, `Classical.choice`, and
`Quot.sound`. The recursive sign entry reaches 1,263 local declarations,
with no dependency on the old ordinary dispatcher or a five-axis sign
dispatcher.

Using the same standalone assembler and Gale table evaluator, the
substitution increased each single-file proof by 24,841 UTF-8 bytes.
The H2 candidate grew from 2,596,501 to 2,621,342 bytes, and the
four-dimensional parent grew from 2,639,976 to 2,664,817 bytes. The
reference H2 SHA-256 is
`4f86f7793930cd2de1fab7d510a626ee64fedddbdfb692ce565edcb9e92ab65f`.
The generator reproduces the checked replacement through `--dispatcher`.
The main dispatcher uses the shared divisor catalog.
[Current ordinary sign proof](RecursiveCatalog.md)
