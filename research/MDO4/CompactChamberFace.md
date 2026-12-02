# Computed remainders for proper-face signs

`CompactChamberFace.evaluate_pos` gives the genuine unitary budget sign
for the same 21 six-axis rows as `SixFaceBudget`. A face lift uses the
existing lower section or a verified proper divisor of that section.
Products of face lifts and principal slacks remain products of their
positive expressions. The proof can therefore check the original
six-axis section with these expressions as generators.

Nineteen rows apply the common-factor construction from
`CompactChamberTable`. Each of rows 25 and 89 has two signed factors.
Both factors are sums of a strict face generator and a small
coefficientwise nonnegative table. Their product is a single strict
generator in the original section's certificate.

The dispatcher, six Lean proof batches, and shared donor module use
137,107 UTF-8 bytes. Their expanded predecessors use 584,669 bytes.
The largest packed coefficient check uses 57,600 bits. In Lean 4.33.1,
the donor module takes 51.17 seconds, the batches take 50.93, 49.53,
38.24, 44.61, 38.50, and 28.19 seconds, and the dispatcher takes 26.93
seconds. The generator checks every complete residual with exact
integer arithmetic.

```sh
python -E -s -B -OO CompactChamberFace.py
```
