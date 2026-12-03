# Six ordinary signs from the principal budget

On these six sections, the genuine budget is used only to obtain the chart for the two or three principal coefficients. The remaining coefficients can be arbitrary nonnegative reals. Group the terms of the original signed section by their nonprincipal exponents. The coefficient polynomial of each group depends only on the principal coefficients. It is nonnegative on every principal chart. The group with zero nonprincipal exponents is strictly positive.

`PrincipalFiberSigns` constructs these groups from the section table and verifies that evaluating them recovers the original value. It uses the coefficientwise sign directly for groups with nonnegative coefficients. For the other groups it checks the cleared numerator using the group's degree and the chart's coordinate degrees. `PrincipalFiberRows` applies the checked signs to rows 0, 3, 7, 9, 40, and 44. These signs include boundary points with zero coefficients.

The fixed Lean 4.33.1 checker compiled `PrincipalFiberSigns` in 28.99 seconds and `PrincipalFiberRows` in 340.63 seconds. Each row exports its original `PositiveOnBudget` proposition.

The standard-library verifier reads the six original Lean tables and repeats all 1,372 packed signs with the same degree and coefficient bounds.

```sh
python -B research/MDO4/PrincipalFiberRows.py
```

The six corresponding leaves of `RectangleRemainderSigns` now use `PrincipalFiberRows.row0_pos`, `.row3_pos`, `.row7_pos`, `.row9_pos`, `.row40_pos`, and `.row44_pos`. The five-axis donors `CompactFiveReuse0.high0` and `high7` also use the new row proofs. On the same projected-cost baseline, changing these eight uses reduces both complete assembled sources by 22,682 bytes. The standalone assembler places `CompactPrincipalSigns` beside `ProjectiveSection` and can omit its extra module slot when it appears in the checked dependency graph.
