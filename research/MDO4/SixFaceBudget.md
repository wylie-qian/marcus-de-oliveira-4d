# Six-axis signs from proper faces

Twenty-one normalized six-axis factors are strictly positive under the actual unitary budget. The nine rows 3, 15, 27, 48, 56, 67, 90, 93 and 99 use the earlier positive combinations. Twelve more rows use signed factors whose terms involving one deleted coordinate are coefficientwise nonnegative. The remaining part is a positive divisor of the corresponding five-axis polynomial. Different factors on the same support may use different faces. The kernel checks the actual projection and physical relabeling for each divisor. [Twenty-one sign theorems](SixFaceBudget.lean) · [Projection](SectionEmbedding.lean) · [Five-axis signs supplying the divisors](FiveSignCases.lean)

None of these 21 rows belongs to the ten coefficient or six principal-slack rows. Together the two sets give 37 strict signs on the six-axis residual table. To obtain a budget theorem for a positive row, its determinant identity must also be verified. [Sixteen direct signs](SixSectionPositivity.lean) · [Square-to-budget implication](SectionBudget.lean)

The generator reconstructs the input degrees and coefficient tables from the fixed matching determinant, applies the original rational multipliers, and writes the corresponding integer Lean certificates. With python-flint 0.9.0 installed, run the following command from the project root and compare the seven generated Lean sources. [Generator](SixFaceData.py) · [Earlier subface data](HoldenSubface.md) · [Factored deletion](ContactBudgets.md)

```sh
python research/MDO4/SixFaceData.py OUTPUT_DIRECTORY
```
