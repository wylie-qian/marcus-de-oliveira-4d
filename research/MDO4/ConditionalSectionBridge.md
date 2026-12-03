# Conditional original entries from the section budgets

Both generated files take the two remaining section obligations as explicit
arguments. `CompactSupportCover.ClosedRows` supplies the budget for every subset
of each of the 18 selected rows. The second argument supplies
`BudgetSymmetry.BudgetOn (SectionSupportTable.activeSet (SixSectionData.axes j))`
for every `j : Fin 103`.

The conclusions are the original types

- `OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1.H2`
- `OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.H1`

The curve-selection theorem already yields a finite injective polynomial
parameter. The generator passes it to the subsequent density argument, removing
a second Noether normalization while preserving the growth theorem and the
section obligations.

From the repository root, with the pinned `lake` environment available, run

```text
python -EsB research/MDO4/OriginalEntries.py --build PATH_TO_BUILD
python -EsB research/MDO4/ConditionalSectionBridge.py --build PATH_TO_BUILD --output PATH_TO_OUTPUT --check
```

An existing source-matched build can be used directly. The generator discovers
the reachable declarations from that build. With `--check`, it then checks the
two standalone sources with the original imports and an explicit type guard,
using one Lean thread and no project overlay. The memory cap defaults to
10,500 MB and can be set with `--memory`.

On the measured source-matched build, the two conditional files leave the
following space under the 512 KiB source limit.

| Conditional source | Bytes | Headroom | SHA-256 |
| --- | ---: | ---: | --- |
| Remaining H2 | 273,011 | 251,277 | `db4ab1ea82ed2744207395d30eb3bc5e831615f6ba1c1809fb7a23fa6e487010` |
| Parent | 316,640 | 207,648 | `b52e9e2dbc012fe3b138071a04de92f646f6f9d5c77b1588a6fb190e89df3f4b` |

The raw unrevised H2 reached the affine-density module and exhausted the
6,500 MB interpreter limit after 208.70 seconds in a diagnostic pass. At the
same limit the parameter-reusing H2 progressed for 252.25 seconds before
exhausting the limit. Both parameter-reusing files passed on Lean 4.33.1 at
10,500 MB. Remaining H2 took 312.24 seconds and the parent took 262.51 seconds.
Both depended only on `propext`, `Classical.choice`, and `Quot.sound`.

## Including the matching rectangles

With `--rectangles`, the generated proof discharges 15 of the 103 six-axis
rows by the rank-two matching-rectangle theorem. A different cover of the
81 five-axis representatives uses the five-cycle argument and twenty closed
six-axis rows. Six of those twenty are among the fifteen rectangles. The
remaining fourteen rows have indices 3, 4, 8, 13, 22, 29, 35, 39, 51,
57, 78, 79, 86 and 98. The finite checks identify the physical relabeling and
containment for each representative. [Cover generator](CompactSupportCover.py) ·
[Rectangle argument and its scope](ContactRectangleBudget.md)

The hypothesis `ClosedOutsideRectangles` gives the budget on these
fourteen rows and their faces. The hypothesis `RemainingFullRows` gives
the budget on the other 74 full supports. The fourteen closed budgets
also cover their own full supports, so the counts sum to 103.

```sh
python -EsB research/MDO4/ConditionalSectionBridge.py --build PATH_TO_BUILD --output PATH_TO_OUTPUT --rectangles --check
```

| Conditional source with rectangles | Bytes | Headroom | Lean 4.33.1 time |
| --- | ---: | ---: | ---: |
| H2 | 289,182 | 235,106 | 271.70 s |
| Four-dimensional parent | 332,721 | 191,567 | 279.05 s |

Both standalone files passed using one thread and a 10,500 MB local
limit. The original-type guards and the counts 88, 14 and 74 passed in
the same runs. Both axiom reports contain only `propext`,
`Classical.choice` and `Quot.sound`. The H2 and parent SHA-256 digests
are `fcda6e5e568399b78a2b0a4841cdb58129d3fef1f866484dcc0db65a83e2f11d`
and `3e93247216a11e4573a359c70cc2794545a6fbdda557d7146c225a480beae1f5`.
