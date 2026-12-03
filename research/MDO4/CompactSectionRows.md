# Two-base squares on the nonrectangle rows

`OMA.MDO4.CompactSectionRows.checkedRows` is the complement of
`ContactRectangleRows.cases`. Lean verifies its cardinality is 88.
The theorem `square_of_mem j hj` returns the same polynomial
identity as the original six-axis square. The theorem
`square_of_not_rectangle j hj` takes nonmembership in the rectangle
set directly. [Selected row interface](CompactSectionRows.lean)

The generator builds the basis and value modules with the Python
standard library. The selector derives the row list from the rectangle
certificate and presents the actual integer checks for just those
88 rows. The per-row recovery verifies the mass and degree box of
its stated factor. From the repository root, reproduce the three
checked-in generated files with the following command. [Generator](CompactSectionRows.py)

```sh
python -E -s -B -OO research/MDO4/CompactSectionRows.py research
```

The three generated files use 79,917 UTF-8 bytes with LF line endings.
With the handwritten recovery module the total is 81,902 bytes. The
previous six-axis entry, kernel, square, and directly imported batches
use 73,072 bytes under the same convention. These figures cover the
named modules and exclude their common prerequisites and any pruning
by standalone assembly.

The initial four published modules built from source with precompiled
prerequisites in the fixed Lean 4.33.1 environment.

| Module | Wall time | Peak working set |
|---|---:|---:|
| Recovery | 20.88 s | 3,645.1 MiB |
| Common kernels | 114.08 s | 3,689.1 MiB |
| All 176 integer values | 1,061.27 s | 5,278.9 MiB |
| Selection and factor checks | 95.56 s | 3,988.0 MiB |

The four measured stages total 21 minutes and 31.79 seconds.
The row 0 and row 11 numerical declarations accounted for 12.60
and 18.12 seconds respectively. The previous three-base builds
for these rows took approximately 81 and 92 seconds wall time.
Those earlier timings include the Lean process and the per-row
dispatch, while the two-base per-row timings come from the
elaboration profile of a shared build.
[Two-base benchmark](CompactSection.md) · [Three-base benchmark](SixKroneckerValue.md)

Lean's declaration audit found 1,977 declarations in 27 modules for
the selected square. Its reachable numerical checks are the compact
two-base checks. Both public square theorems use only `propext`,
`Classical.choice`, and `Quot.sound`. In this build the union of
reported declaration ranges occupies 2,155,697 raw UTF-8 bytes,
compared with 2,062,784 for the earlier full-row square. Those counts
include the original shared factor tables before standalone packing.

## Direct coefficient and degree bounds

The transformed coefficient bound uses independent checks for the
quadratic and cubic coefficient masses. It reuses the same two bases.
[Scalar checks](CompactSectionPolarMass.lean)

For a singleton direction \(u\), the two Hessians \(H(\mathbf1)\)
and \(H(u)\) share six checked kernel columns in an integral basis.
The first two are \(u\) and \(\mathbf1\). The height quadratic is
constant in this direction. Set \(D=3K(g)\), \(m=C(g)\), and
\(q=T(g,u,g)\). The cleared Hessian is
\[
H(m\mathbf1-Dg)+t\,H(3q\mathbf1-Du).
\]
After conjugation, its linear part is supported in the last eight rows
and columns. The constant part sends the first two columns to
\(-D H(u)g\) and \(-D H(\mathbf1)g\), both supported in the same
last eight rows after the transpose basis change. Every nonzero
determinant term uses two of those rows in constant columns, so
at most six rows contribute a factor of \(t\). The specialization
at the other coordinates equal to zero gives the exceptional
quadratic \(K(e)=2\). [Singleton degree proof](CompactSectionSingleton.lean)

The numerical modules are identical across the two builds. The
selection with the direct bounds compiled in 107.03 seconds using
the same 176 checked values. The dependency audit found 1,856 local
declarations and excluded the older six-axis numerical, coefficient
bound, and general degree proofs from that closure. The raw source
range count is 2,148,699 bytes before packing the factor tables.
