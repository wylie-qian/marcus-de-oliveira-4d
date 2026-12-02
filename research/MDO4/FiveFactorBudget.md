# Positive divisors on four-axis faces

The five-axis polynomials at rows 10, 40, 63 and 64 of the residual table are strictly positive on the actual unitary budget. Their upper supports are \((0,1,3,6,7)\), \((0,3,5,7,10)\), \((3,4,5,6,7)\) and \((3,4,5,7,8)\). These are four further rows beyond the forty covered by direct coefficients, principal slack and deletion of the whole polynomial. [FiveFactorBudget.lean](FiveFactorBudget.lean)

Seventeen factors, counted with multiplicity, suffice for the four products. Five factors have negative coefficients. For each signed factor \(F\), choose a coordinate whose positive powers have nonnegative coefficients. Setting this coordinate to zero gives a divisor \(D\) of a known four-axis polynomial. The data verify the divisor, its cofactor, the physical relabeling and the upper factor product with exact integral arithmetic. On the segment from the origin every contracted unitary budget stays strict. The lower polynomial stays positive, so its divisor, positive at the origin, stays positive throughout the segment. Restoring the coordinate then gives \(F\ge D>0\). [Divisor interpolation and integer product tests](SectionFactorization.lean) · [Actual cost region](SectionFactorBudget.lean) · [Lower-face transfer](SectionDominance.lean)

The inputs come from the factor list in the exact arithmetic classification. The four-axis quotient is reconstructed independently from its signed coefficient table. [FiveFactorData.py](FiveFactorData.py) · [Checked-in data](FiveFactorData.lean) · [Earlier classification](ContactBudgets.md)

```sh
python research/MDO4/FiveFactorData.py regenerated-factors.lean
git diff --no-index research/MDO4/FiveFactorData.lean regenerated-factors.lean
```
