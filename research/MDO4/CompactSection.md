# Common-kernel elimination for matching sections

Put the largest encoded ordinary coordinate last and write the gap as
\(g=g_0+t u\). In the adapted height basis, let \(J=H(\mathbf 1)\)
and \(B=H(u)\). A unimodular change inside the ten-dimensional
kernel of \(J\) places seven common kernel directions of \(J\) and
\(B\) first for ordinary axis 0. The two hard sections of indices
0 and 11 both place axis 0 last. The certificate checks the basis,
the transformed integer direction matrices and their common support
with the Lean kernel. [Integral basis certificate](CompactSectionBasis.lean)

Let \(D\) be the combined trailing update from \(t B\) and the
height term. Let \(L\) be the column-scaling diagonal. At each
iteration, \(D\) vanishes in the leading rows and columns awaiting
elimination. The diagonal \(L\) equals one on these positions.
With current scale \(d\), pivot \(p\), and ordinary unscaled
Bareiss numerator \(N(A)\), the step is
\[
N(A L+dD)=d\big((N(A)/d)L'+pD'\big).
\]
Primes here denote dropping the first row or column as appropriate.
The determinant relation for a matrix of size \(n\) multiplies its
determinant by \(p^{n-2}\). This carries the preceding scale into
the smaller determinant. The evaluator uses ordinary integer
elimination when no leading pivot or exact division is available.
[Exact update and determinant proof](CompactSectionSchur.lean)

The matching quadratic and cubic are affine in \(t\), since the
axis vector satisfies the matching quadrics and its own height
quadratic vanishes. Both are evaluated from the smaller gap, with
the affine terms appended at the end. The signed factor combines the
exponents first and uses one integer power per monomial at a power-of-two base.
[Height evaluator](CompactSectionHeight.lean) · [Factor evaluator](CompactSectionValue.lean)

The check for section 0 uses the original axis order, the original
signed factor, and the three bases \(2^{31},2^{32},2^{34}\). It
proves the equality of multivariate polynomials \(E=-432q^2\)
through the same exact coefficient recovery theorem as the original
calculation.
[Checked section](CompactSectionCheck.lean) · [Original calculation](SixKroneckerValue.md)

On the fixed Windows Lean 4.33.1 environment with precompiled
imports, the section check took 43.97 seconds wall time and
40.91 seconds of Lean CPU. The observed peak working set was
5,203.7 MiB. The original three-base check for the same section
took about 81 seconds with a 5.97 GiB peak. The timings cover
section 0 and exclude the one-time proof and basis builds.

The name of the polynomial identity is
`OMA.MDO4.CompactSectionCheck.square_zero`. To reproduce the
measurement, build `CompactSectionSchur`, `CompactSectionValue`,
`CompactSectionHeight`, and `CompactSectionBasis` before timing
`CompactSectionCheck.lean` with `lake env lean`.
The determinant transfer and the resulting square use only the Lean
axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Integer evaluations on all six-axis sections

All 103 six-axis sections passed two exact determinant checks in one
Lean 4.33.1 process with precompiled research imports. The bases were
\(2^{38}\) and \(2^{40}\), with the coordinate ordering preserved
and the mixed degree box supplying the positional weights. Each
check used `decide +kernel`. The shared transfer theorem converts
the checked determinant into the actual integer eliminant value.
[Mixed degree proof](CompactSectionMixedDegree.md) · [Coefficient bound](CompactSectionBound.md)

| Measured build | Wall time | Peak working set |
|---|---:|---:|
| Seven common-kernel basis certificates | 128.44 s | 3,690.6 MiB |
| All 206 determinant evaluations | 1,332.90 s | 5,347.1 MiB |

The timed evaluation build used 1,311.78 seconds of Lean CPU and
reported no errors or warnings. The two measured stages total
24 minutes and 21.34 seconds. The measurement covers the numerical
layer with precompiled imports. The whole standalone proof has a
separate source and runtime requirement.

The basis, determinant transfer, and numerical checks on rows 11 and 102
use only `propext`, `Classical.choice`, and `Quot.sound`.

From the repository root, generate the exact input files with the
following command. The generator reproduced both files from the
measured build byte for byte. [Standard-library generator](CompactSectionFullValues.py)

```sh
python -E -s -B -OO research/MDO4/CompactSectionFullValues.py generated \
  --sample-name CompactSectionAllSamplesFull
```

Use the fixed Lake environment and point `LEAN_PATH` at the compiled
research modules and the output directory for the generated basis.
Build `CompactSectionAllBasis.lean` first with the generated directory
as the Lean root. Time `CompactSectionAllSamplesFull.lean` with the
same root and the generated basis already compiled.
The generator accepts repeated `--exclude ROW` arguments to leave out
zero-based section indices covered by a separate certificate.

The theorem `CompactSectionSixSquare.square_of_samples` recovers the
polynomial square for a selected section given its two checked integer
values. The coefficient bound and the degree bound are proved for
the matching section itself. [Lean single-section recovery](CompactSectionSixSquare.lean)

The degree proof, shared arithmetic, and single-section interface took
57.02, 62.26, and 95.01 seconds respectively with precompiled imports.
The last build includes the exponent checks for all 103 factor tables.
The complete polynomial identities on rows 11 and 102 were checked
using the two mixed-radix values. Both identities and the general
recovery theorem use only `propext`, `Classical.choice`, and `Quot.sound`.
