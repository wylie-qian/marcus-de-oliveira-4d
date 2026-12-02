# The thirty-four ordinary six-axis chamber signs

The six-axis cases in `HoldenChambers.json` are all single-chamber
identities in their original ordinary coordinates. Lean verifies
the integer factorization of each signed matching table and the
nonnegative remainder of each cone identity. The strict anchor is
present even if one or more coordinates vanish.
[Original chamber certificates](HoldenChambers.md) · [Exact cone checker](FiveChamberCertificate.lean)

For twenty-five rows, the generators are products of coordinates
with squares, ordinary cost polynomials, principal slacks or
positive face divisors. The physical stabilizer verifies the
ordered embeddings into the six-axis support. An exact division
and the positive-origin argument establish each face divisor from
the already verified three-, four- or five-axis table.
[Face divisors](SixChamberFaces.lean) · [Twenty-five signs](SixChamberStraight.lean)

The nine other rows use principal compression or merged and shifted
singleton costs. If \(u=1-x_i x_j\) is the principal slack, the
compressed budget sets the removed principal coordinate \(x_j\)
to zero, divides each nonprincipal coefficient by \(u\) and
retains the other principal coefficients. The same unitary still
satisfies the strict cost inequality. For each rescaled generator,
Lean checks that the donor is independent of the removed axis
and that its free degree is at most \(D\). Its cleared evaluation
is \(u^D\) times the donor on the compressed budget.
[Unitary projections](SixChamberProjection.lean) · [Merged and shifted costs](SixChamberMergedCosts.lean) · [Nine signs](SixChamberProjected.lean)

The generated files can be reproduced with
`python -B -OO SixChamberData.py MODULE MODULE.lean` for the face
and straight modules, and
`python -B -OO SixChamberProjected.py MODULE MODULE.lean` for the
projected modules. The scripts use the tabulated axis order in the
Lean data and decode exponents according to the order in their source.
[First generator](SixChamberData.py) · [Second generator](SixChamberProjected.py)
