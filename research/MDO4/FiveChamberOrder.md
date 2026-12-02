# Three ordered five-axis sections

Rows \(19,43,44\) each split into the two weak orders of a pair of
coordinates. In either order the larger coordinate is the smaller
plus a nonnegative excess. Lean verifies that substituting this
linear expression into the exact coefficient tables gives the
corresponding cone identities.

The generator signs hold in the original coordinates. When a
generator lowers the larger coordinate to the smaller, the strict
unitary budget is preserved by nonnegativity of the corresponding
ordinary mass. The polynomial substitution theorem transfers the
strict signs to the ordered coordinates. The certificate keeps a
strict anchor at excess zero and at vanishing ordinary coordinates.
[Coordinate and cost proof](FiveChamberCoordinates.lean) · [Exact checks](FiveChamberOrder.lean)

Run `python -B -OO FiveChamberOrder.py FiveChamberOrder.lean` to
reconstruct the tables and witnesses from the original chamber data.
[Generator](FiveChamberOrder.py) · [Original certificates](HoldenChambers.md)
