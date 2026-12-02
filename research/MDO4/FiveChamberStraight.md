# Five-axis certificates in the original coordinates

Rows \(14,20,25,33,51,53,56\) admit strict positivity identities
directly in their ordinary block coefficients. For each tabulated
factor \(F\), the certificate proves

\[
M F=R+\sum_i c_i x^{\alpha_i}G_i,\qquad M>0,\quad R\ge0,\quad c_i\ge0.
\]

Each \(G_i\) is a squared difference, a unitary cost polynomial, a
principal slack, or a divisor of a positive lower-dimensional matching
factor. For the divisors the exact factorization and positive value at
the origin transfer positivity from the entire three- or four-axis
table along the budget ray. The stabilizer table verifies the
corresponding physical axis embeddings.
[Unitary cost generators](FiveChamberGenerators.lean)

The chamber checker verifies exact integer coefficient identities and
requires a positive constant term or a strict generator with a positive
constant multiplier. This supplies strict positivity even when any
ordinary coordinate vanishes. A second exact identity checks the product
of the positive factors against the original section polynomial.
[Exact cone checker](FiveChamberCertificate.lean) · [Verified sections](FiveChamberStraight.lean)

The generated Lean tables and witnesses can be reconstructed from
`HoldenChambers.json` and the signed matching tables by running
`python -B -OO FiveChamberData.py FiveChamberStraight.lean`.
[Original chamber certificates](HoldenChambers.md) · [Generator](FiveChamberData.py)
