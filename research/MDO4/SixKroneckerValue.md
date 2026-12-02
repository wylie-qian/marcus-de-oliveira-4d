# Integer evaluations of the residual six-axis sections

`SixSectionData` records the 103 supports and their normalized signed
factors. It exchanges the first and last coefficient coordinates in rows
0 and 11, along with the matching axis labels. This puts a quadratic
coordinate last in both rows. The common coefficient table contains
57,691 terms and can be regenerated with `python-flint==0.9.0`.

```sh
python -B -OO research/MDO4/HigherSectionData.py 6 research/MDO4/SixSectionData.lean
```

For a selected support the three integer bases are \(2^{31}\),
\(2^{32}\) and \(2^{34}\). At each base \(b\) the six coefficients are
\(b^{7^j}\) for \(0\le j<6\). The check uses the actual gap
\(g=e+\sum_a b^{7^a}T_{I_a}\). It verifies \(K(g)\ne0\) and the
determinant of the integral matching Hessian after extracting its ten
common height-kernel column factors. The checked equality gives
\(E(g)=-432q(b,b^7,b^{49},\ldots,b^{16807})^2\) at that base.
[Integer kernel check](SixKroneckerKernel.lean) · [Reduced determinant](ReducedHeightValue.lean)

The three bases have magnitude product \(2^{97}\), strictly greater than
every coefficient difference between the eliminant and the proposed
square. Their distinct nonzero values allow recovery of the whole
polynomial from the three checked integers. Every recorded factor has
coordinate degrees at most three and coefficient mass at most
\(2^{16}\), as checked in `SixKroneckerSquare`. Its
`square_of_checked` theorem takes the three integer checks for a single
row. Each batch module gives these checks for its displayed range.
[Coefficient bound](SharpSectionBound.md) · [Several-base recovery](KroneckerBases.lean) · [Section square](SixKroneckerSquare.lean)

`checkedRows_eq_univ` certifies coverage of all 103 rows. The theorem
`SixKroneckerValue.square` supplies the full polynomial identity for any
of them. The 309 integer checks use Lean 4.33.1's kernel. The three values
for row 0 took 81 seconds, with a peak working set of 5.97 GiB. The checks
for row 11 took 92 seconds, with a peak of 6.42 GiB. The final batch of
rows 98–100 took 204 seconds, with a peak of 6.34 GiB.
[Complete section square](SixKroneckerValue.lean)
