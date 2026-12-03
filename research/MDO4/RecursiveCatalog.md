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
book. Twelve are direct coefficient or principal checks. The other
forty use 182 divisor choices from 56 proper faces. The generated Lean
tables use 51,366 UTF-8 bytes before the common proof code.

```sh
python -E -s -S -B -OO RecursiveCatalogPrograms.py output
python -E -s -S -B -OO RecursiveCatalogPrograms.py output --check
```

The fixed Lean build checked five representatives end to end. Rows
`11`, `25`, `33`, `59`, and `3` exercise the principal, reconstructed
factor, CFF, coefficient, and product rules respectively. The same tables
can be reproduced separately.

```sh
python -E -s -S -B -OO RecursiveCatalogPrograms.py sample --rows 11 25 33 59 3
```

Removing forty paths from the audited H2 reachability graph drops 105,344
bytes of old assembled declarations before inserting the new proof.
Repacking the 52-row catalog and its proof code gives a projected
H2 source size of 2,565,191 bytes, a decrease of 31,310 bytes from the
reference candidate. The currently active ordinary dispatcher still uses
the original branches.
