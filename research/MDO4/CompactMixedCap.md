# The mixed two-principal section

`CompactMixedCap.evaluate_pos` is a `SectionFactorBudget.PositiveOnBudget`
proof for six-axis row 22, whose axes are `(0,1,3,4,9,11)`. The budget
uses the actual unitary costs of `MixedCapParameters.projection`.

Write the six coefficients as `(a,b,c,d,e,f)`, set `u = 1 - ab`, and put
`(t,C,D,E,F) = (b,c,d,e,f) / u`. The two principal projections of the
same unitary give costs on `(a,C,D,E,F)` and `(b,C,D,E,F)`. These are the
inputs to the nonnegative generators from `MixedCapCosts`. Crossed,
spectral and merged costs are expanded from these algebraic formulas.
The square generators use the square of the corresponding real
difference.

The proof keeps the cap boundary `bc = u` on the low side. Below the cap
the last coordinate occurs quadratically. The constant coefficient is
five-axis row 7. The two other coefficients are extracted from the
actual six-axis table. Their normalized numerators are computed by the
binomial formula for `1 + at`. On the `E < 1` and `E ≥ 1` charts, each
numerator is a sum of nonnegative polynomial multiples of the projected
costs and a polynomial with nonnegative coefficients. For these four
signs the common denominators are `1`, `1`, `2` and `4`. The common
checker computes each residual rather than storing its coefficients.

Above the cap with `f > 0`, retain the chart in
`DoubleDCFHighParameters`. The second DCF bound supplies the positive
denominator for the last coordinate. The certificate has common
denominator `16`, 216 positive monomial multiples, and the strict
`t²` anchor. If `f = 0`, five-axis row 7 supplies strict positivity
directly. In every case the reflected checks are exact integer
calculations, including the comparison with the original table. The
high mask uses width 23 in place of 87. The accumulated integer
evaluation uses `LaurentFastValue` and has a proof that it equals the
unaccumulated Laurent expression.

The paired discriminants alone leave a positive root on this section.
Take `(a,b,c,d,e) = (1/10,1/14,1/5,5,65)` and let `f` be the positive
root of `138670810 f² - 62947158 f - 209836495`. The finite height is
well-defined and all 210 paired discriminants are positive. The slack,
merged DCF, second DCF, and first shifted CCF inequalities hold. The
other shifted CCF inequality is violated at this point.
`python CompactMixedCapObstruction.py` verifies these claims with
arithmetic in the real quadratic field.

Run `python CompactMixedCapGenerate.py <directory>` from
`research/MDO4` to regenerate the three certificate modules. The
generator independently expands the integer residue for each of the
four low signs and the high chart, and checks the strict high anchor.
The calculation uses the Python standard library. The checked weights
are in `mixed-cap-compact-weights.json`.

In the pinned Lean 4.33.1 build, the public interface checks at the
original row 22 type and depends on `propext`, `Classical.choice` and
`Quot.sound`. Recompiling the high certificate with one thread and a
6,500 MB Lean allocator cap took 74.76 seconds. The original H2 and
parent types have the same three axioms when the row 22 call is
substituted in the frozen signed build.

On the original signed baseline, replacing the seven old row 22
namespaces saved 26,377 bytes in each exact-source candidate. H2 went
from 2,104,294 to 2,077,917 bytes, and the parent went from 2,147,769 to
2,121,392 bytes. The unchanged submission lint reported the 512 KiB
size cap for both files.
