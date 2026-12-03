# Shared certificates for ordinary section signs

The catalog uses the same strict unitary budget for the direct coefficients,
principal slack, factored expressions, CFF, and products of checked costs.
The public `Rule.positive` turns an accepted finite rule into
`SectionFactorBudget.PositiveOnBudget`. The ordinary coordinates may vanish.
[Catalog](RecursiveSectionCatalog.lean)

Each proper face records its initial factor list once. The donor book
recovers the last factor and selects the factors of a requested divisor.
An exact product check and a positive constant prove the donor's sign along
the budget ray from the origin. The three-, four-, and five-axis signs are
the already checked `ThreeAxisBudget`, `NineMaximizers`, and `CompactFiveSigns`
entries. `Guard.proof` checks physical relabelings and propagates the sign
through products.

For a direct rule the common positive factors stay in factored form on the
right side of the cone certificate. Clearing denominators gives an integer
remainder with nonnegative coefficients. The checker verifies both its
individual variable degrees and a bound on its coefficient height. The
signed Kronecker test evaluates a monomial by one integer shift at its
mixed-radix point. `RecursiveRadixValue.check_eq` identifies the result
with the existing exact box test.
[Radix evaluation](RecursiveRadixValue.lean)

The generator recovers 52 ordinary rules from the existing certificate
book. The ordinary dispatcher uses 50, including twelve direct
coefficient or principal checks. It reuses a catalog of 182 divisor
choices from 56 proper faces. The selected Lean tables use 45,625
UTF-8 bytes before the common proof code. Rows `48` and `93` retain
their original proofs after their replacement checks reached the
kernel limit configured by `--memory=7300`.
[Ordinary dispatcher](RectangleRemainderSigns.lean)

```sh
python -E -s -S -B -OO RecursiveCatalogPrograms.py . --retain 48 93 --dispatcher RectangleRemainderSigns.lean --check
```

The fixed Lean build checked all 182 donors and all 50 selected rows.
Both original `OMA.solution` declarations rechecked through the updated
dispatcher with `propext`, `Classical.choice`, and `Quot.sound` as their
only axioms. Rows
`11`, `25`, `33`, `59`, and `3` exercise the principal, reconstructed
factor, CFF, coefficient, and product rules respectively. Their smaller
sample can be reproduced separately.

```sh
python -E -s -S -B -OO RecursiveCatalogPrograms.py sample --rows 11 25 33 59 3
```

Repacking the actual checked dependencies with the same standalone
assembler and Gale table evaluator reduces each candidate by 13,588
UTF-8 bytes. H2 goes from 2,596,501 to 2,582,913 bytes and the
four-dimensional parent from 2,639,976 to 2,626,388 bytes. The reference
H2 SHA-256 is
`4f86f7793930cd2de1fab7d510a626ee64fedddbdfb692ce565edcb9e92ab65f`.

The same donor catalog also has a checked proof of row 75 on two weakly
ordered charts. Its isolated dispatcher substitution saves another
15,857 bytes in each candidate.
[Ordered row 75](RecursiveCatalogOrder75.md)
