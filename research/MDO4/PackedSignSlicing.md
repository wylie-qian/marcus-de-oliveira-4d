# Packed coefficient checks with interpolation

A cleared Laurent numerator can have a large mixed-radix degree box even after
its named factor powers are cached. `PackedSignSlicing` puts one coordinate
first, holds the remaining coordinates at their packed integer point, and
packs each univariate coefficient separately.

For degree at most \(d\), supply an integer matrix \(W\) and a positive integer
\(a\) with
\[
 \sum_{t=0}^{d} W_{jt}t^k=a\,\mathbf 1_{\{j=k\}}
 \quad (0\le j,k\le d).
\]
`Interpolates` checks these small integer identities. `weightedValue_eval`
extends them to every integer polynomial of degree at most \(d\). The
individual scaled coefficients retain the original absolute coefficient
bound multiplied by \(a\). Each call to `checkBox` then uses only the other
coordinates and the corresponding smaller mixed-radix box.

`SectionExpression.nonneg_of_interpolation_signs` applies this calculation to
an integer evaluator proved to agree with an arithmetic expression.
`SectionExpression.nonneg_of_sliced_signs` accepts a different evaluator with
a direct proof of agreement on the sliced coefficients. This lets the client
share the expensive evaluation of named factors that are constant in the
selected coordinate. The remaining height and degree calculations use the
original expression. All sign tests use the Lean kernel.
