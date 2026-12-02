# Integer evaluations of the residual four-axis sections

The forty residual four-axis supports use the same order as the canonical
budget table. `FourSectionData` gives each ordered support and the signed
integer coefficients of its normalized root \(q\), with \(q(0)=1\).
The generator obtains the supports from the 24 stabilizer actions and
filters out the translates covered by the five-cycle slice. It computes
each root with the exact polynomial determinant routine.
[Residual budget target](FiniteBudgetTarget.lean) · [Polynomial determinants](EliminantSections.md)

For each support, Lean forms \(g=e+\sum_a v_a T_{I_a}\), with
\(v=(b,b^7,b^{49},b^{343})\) and \(b=2^{216}\). A separate
`decide +kernel` proof checks \(K(g)\ne0\) and evaluates the integer
determinant of \(H(C(g)\mathbf1-3K(g)g)\). The checked value is
\(-3^{14}K(g)^{12}(4q(v))^2\). The cleared-height identity gives
\(E(g)=-432q(v)^2\) in `eliminant_residual_encoding`. The polynomial
recovery uses this integer equality with the degree and coefficient
bounds. [Integer evaluator](ExactDeterminant.lean) · [Encoded values](FourKroneckerValue.lean)

Lean 4.33.1 checked the forty evaluations in 342 seconds, with a peak
working set of 4.45 GiB in the Lean verification process.

To reproduce the signed table from the repository root with
`python-flint==0.9.0`, run the generator with size `4` and a destination.

```sh
python -B -OO research/MDO4/HigherSectionData.py 4 research/MDO4/FourSectionData.lean
```
