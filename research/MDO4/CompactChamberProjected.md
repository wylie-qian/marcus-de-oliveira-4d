# Computed remainders with projected cost generators

`CompactChamberProjected.evaluate_pos` certifies the same nine rows as
`SixChamberProjected`. `CompactChamberExtra61.row61_pos` uses the same
construction for one additional row. The analytic generator proofs
retain their budget restrictions and their positive projection
denominators. The checks compute the original-coordinate residuals
from the shared six-axis section, grouped weights, and the generators.
Small donor tables remain where the projection needs their individual
degrees. Whole lower sections are referenced directly.

The three numbered Lean proof batches and their dispatcher use 113,530
UTF-8 bytes. The corresponding expanded sources use 345,463 bytes.
The row 61 declaration uses 4,728 bytes including its module header.
The expanded row 61 block uses 23,559 bytes. All checks compile with
Lean 4.33.1. The numbered batches take 41.67, 40.18, and 42.21 seconds,
the dispatcher takes 21.33 seconds, and row 61 takes 25.35 seconds.

The generator reruns the integer computations and checks the Lean
source text.

```sh
python -E -s -B -OO CompactChamberProjected.py
```
