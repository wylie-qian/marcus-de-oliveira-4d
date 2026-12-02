# Compact strict signs for all 88 ordinary six-axis rows

`CompactChamberSigns.evaluate_pos` takes the same row membership and
proves the same strict unitary budget sign as `SixSignCases.evaluate_pos`.
It applies on the full nonnegative orthant under the strict budget,
including rows on coordinate boundaries.

The compact dispatch uses computed-remainder certificates for 64 rows.
It also uses the 16 direct coefficient or principal-slack signs and the
dedicated proofs for rows 0, 4, 7, 8, 22, 26, 35, and 72. On the ordered
row 75 the two weak orders cover every coefficient vector. The DFF
projection reads the slope tables directly from the original six-axis
polynomial, clears a positive denominator, and tests the resulting
integer coefficients against the grouped generator weights. Row 41
uses that compact certificate on its low chamber and retains its
existing high-chamber proof and zero-coordinate face argument. For row
21 the computed residual tests use the existing Bernstein coefficients.

The source and table comparisons count the replaced declarations and
exclude shared dependencies. The expanded denominator, cost and proper
divisor declarations that both versions reuse are included only in the
shared baseline. Sparse table totals use one dictionary from the
original data and deduplicate against that baseline.

| Certificate group | Expanded UTF-8 bytes | Compact UTF-8 bytes |
| --- | ---: | ---: |
| Straight | 567,701 | 128,187 |
| Projected | 345,463 | 114,626 |
| Proper faces | 584,669 | 137,107 |
| Extra | 129,129 | 30,601 |
| Crossed and disjoint | 155,423 | 69,502 |
| DFF slopes | 144,743 | 29,122 |
| Two singletons | 53,811 | 20,350 |
| Dispatcher and shared checker | 2,265 | 10,882 |
| Total | 1,983,204 | 540,377 |

The raw unique sparse table payload falls from 64,689 to 17,793 bytes.
The comparison is reproducible against the expanded sources.

```sh
python -E -s -B -OO CompactChamberMeasures.py
```

The straight, projected and proper-face batches have their own
verification notes. The following Lean 4.33.1 timings include importing
the already compiled dependencies.

| Compiled modules | Seconds in order |
| --- | --- |
| Shared table checker, weak-order bridge | 25.59, 22.28 |
| Rows 54, 57, 75 | 34.84, 35.99, 41.32 |
| Projected DFF chart, rows 33, 37, 42, row 41 low, row 41 | 22.34, 31.10, 29.90, 30.05, 28.57, 22.91 |
| Two-singleton middle signs, row 21 | 27.67, 38.78 |
| Dispatcher, dependency audit | 20.56, 22.02 |

`CompactChamberSignsAudit.lean` checks equality of the two row sets
with `decide +kernel` and traverses the actual declarations of the
compact theorem. The audit visits 7,289 declarations in 177 project
modules and finds no replaced six-axis sign module. The row 21 proof
uses its shared Bernstein data without the old residual certificate
and boundary table. `#print axioms` reports `propext`,
`Classical.choice`, and `Quot.sound` for the full entry point.
