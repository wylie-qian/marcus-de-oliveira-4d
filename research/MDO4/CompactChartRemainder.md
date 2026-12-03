# Standalone chart remainder certificates

The 2,596,501-byte remaining-H2 candidate has 6,032 declarations across 461 assembled namespaces. Theorem declarations occupy 1,729,905 bytes, other declarations occupy 737,298 bytes, and scope and surrounding text occupy 129,298 bytes. Two projective remainders for row 8 occupy 38,616 bytes. Eighteen unit-interval charts for rows 22, 24, and 28 store another 48,612 bytes of literal remainders, including 32,716 bytes for rows 24 and 28. The nine radial coefficient lists for row 63 occupy 12,616 bytes.

`CompactChartRemainder` computes the difference between the cleared polynomial and the weighted generator sum. `SectionExpression.checkNonnegativeAt` checks the degree and coefficient-height bounds and then checks nonnegativity of the coefficients in that integer box. The generators retain their real sign proofs. The existing interval cover and the positive projective denominator transfer the result to the original coordinates. Both projective remainders for row 8 and the fourteen interval remainders for rows 24 and 28 use this rule.

The nine row-63 coefficient lists use the existing `PackedProofTables.read` decoder. The transformer checks that each encoding decodes to the input list in the given term order. The original row-22 certificates and the disjoint projection identities retain their original arithmetic paths. The three rewritten groups save 38,840, 32,338, and 11,111 bytes respectively, with 4,636 bytes of shared definitions and proofs.

Run the transformer after `GaleStandaloneSections.py`.

```sh
python research/MDO4/CompactChartRemainderTables.py OUTPUT GALE_H2.lean GALE_PARENT.lean
```

| Candidate | Gale section tables | Shared chart certificates | Bytes saved |
| --- | ---: | ---: | ---: |
| Remaining H2 | 2,596,501 | 2,518,848 | 77,653 |
| Four-dimensional parent | 2,639,976 | 2,562,323 | 77,653 |

The unchanged `tools/check.sh` at `2c4bdabc626e` reported `file larger than 512 KiB` as the only error for each complete candidate. The kernel runs replay the selected declarations in the fixed Lean 4.33.1 environment. The two row-8 charts took 35.95 seconds, the six row-24 charts took 39.09 seconds, and the eight row-28 charts took 51.20 seconds. The exact equality of all nine decoded row-63 lists with the original lists took 30.67 seconds. The row-63 Laurent consumer `q02_large_checked` took 36.94 seconds with the original table and 31.46 seconds with the packed table. The audited declarations use `propext`, `Classical.choice`, and `Quot.sound`.

The broader computed-remainder experiment removed 100,623 bytes from each file. On the same row-22 declaration it increased the scoped run from 73.05 seconds to 137.66 seconds. The standalone probe that recomputed the row-63 slices from the Gale evaluator was stopped after 225.06 seconds. The transformer uses the narrower set described above.
