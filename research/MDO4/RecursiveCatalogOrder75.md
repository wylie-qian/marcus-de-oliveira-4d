# Row 75 with shared ordered certificates

The two orders compare the same two ordinary coordinates. In either
order, the larger coordinate is the smaller one plus a nonnegative
excess. `RecursiveCatalogOrdered.section_pos` uses the checked ordered
remainder on the appropriate chart. Its guards are evaluated on the
original coordinates under the genuine unitary budget. Both charts
include the equality case.

Both charts use a single list of 27 guards. The eleven physical donor
references use seven of the already verified catalog choices. The
other guards are costs or squares. The weights come from the existing
row 75 certificate in `HoldenChambersExtra.json`. The generator checks
the archived factorization and both coefficient remainders before
writing the Lean data.
[Ordered rule](RecursiveCatalogOrdered.lean) · [Row 75](RecursiveCatalogSigns75.lean)

```sh
python -E -s -S -B -OO RecursiveCatalogOrder75.py RecursiveCatalogSigns75.lean --check
```

The fixed Lean build checked
`OMA.MDO4.RecursiveCatalogData.row75_pos` on the shared catalog. An
isolated substitution for the row 75 branch also checked both original
`OMA.solution` declarations with `propext`, `Classical.choice`, and
`Quot.sound` as their only axioms. Reassembling those dependencies
reduced each single-file candidate by a further 15,857 bytes compared
with the 50-row catalog. The H2 source is 2,567,056 bytes and the
four-dimensional parent is 2,610,531 bytes. The default dispatcher
retains its existing row 75 branch.
