# Positive proper-face certificates on fourteen five-axis supports

The fourteen rows are 0, 1, 2, 4, 12, 23, 26, 30, 52, 59, 62, 67, 68 and 70 of the residual five-axis table. Their normalized factors are strictly positive on the actual unitary cost region, including points with zero ordinary coefficients. The public entry point states this directly for the signed coefficient table of each row. [FiveSubfaceBudget.lean](FiveSubfaceBudget.lean)

Each signed factor has an integer identity

\[
   a F=bG_0+R+\sum_m c_m x^{u_m}G_m .
\]

Here \(a,b>0\), all coefficients of \(R\) and all \(c_m\) are nonnegative, and each \(G\) is positive on the budget. An unshifted term supplies strict positivity even when some coordinates vanish. The generators are principal slacks, factors on a three- or four-axis face, or products of earlier generators. Deleting coordinates reduces the cost because actual unitary block costs are nonnegative. The physical stabilizer transports the resulting budget to its lower representative. A divisor positive at the origin stays positive along the budget segment because its complete lower polynomial stays positive there. [Coordinate embeddings](SectionEmbedding.lean) · [Divisor signs](SectionFactorBudget.lean) · [Combination rule](SectionCombination.lean)

The Lean checks use arbitrary-precision integer arithmetic. A degree bound and a coefficient mass bound turn one sufficiently large integer evaluation into a polynomial identity over any commutative ring. Each generated row proves the face mapping, the lower divisor identity, the multiplier decomposition and the complete upper factorization. [Expression check](SectionExpression.lean) · [Rows 0–3](FiveSubfaceFirst.lean) · [Rows 4–7](FiveSubfaceSecond.lean) · [Rows 8–11](FiveSubfaceThird.lean) · [Rows 12–13](FiveSubfaceFourth.lean)

The generator reads the exact rational multipliers, clears their denominators, and reconstructs the residual coefficients and the integral face quotients. With python-flint 0.9.0 installed, running the command below in the repository writes the five Lean files to an existing output directory. [Generator](FiveSubfaceData.py) · [Earlier classification certificate](HoldenSubface.md)

```sh
python research/MDO4/FiveSubfaceData.py OUTPUT_DIRECTORY
```
