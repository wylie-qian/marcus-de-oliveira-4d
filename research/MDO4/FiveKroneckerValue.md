# Integer evaluations of the residual five-axis sections

`FiveSectionData` records the ordered axes and signed integer coefficients
of the normalized section root \(q\) for seventy-three residual supports.
Each constant term is one. The table generator takes the same 24
stabilizer actions as the finite budget cover and omits the supports
already covered by the five-cycle slice. It computes the roots from exact
polynomial determinants. [Residual support definition](FiniteBudgetTarget.lean) · [Coefficient generator](EliminantSections.md)

For each support, put \(g=e+\sum_a v_a T_{I_a}\) at
\(v=(b,b^7,b^{49},b^{343},b^{2401})\), where \(b=2^{216}\). The kernel
checks the nonzero quadratic \(K(g)\) and the exact integer determinant
\[
\det H(C(g)\mathbf1-3K(g)g)=-3^{14}K(g)^{12}(4q(v))^2 .
\]
Each check uses the final signed pivot of fraction-free elimination.
The verified determinant equality yields \(E(g)=-432q(v)^2\) in
`eliminant_residual_encoding`. [Kernel determinant](ExactDeterminant.lean) · [Encoded value theorems](FiveKroneckerValue.lean)

The complete Lean 4.33.1 run took 61 minutes and 16 seconds, with a peak
working set of 6.60 GiB in the Lean verification process.

To regenerate all 15,621 signed terms from the repository root with
`python-flint==0.9.0`, run

```sh
python -B -OO research/MDO4/HigherSectionData.py 5 research/MDO4/FiveSectionData.lean
```
