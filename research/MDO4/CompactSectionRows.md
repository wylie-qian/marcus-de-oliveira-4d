# Two-base squares on the nonrectangle rows

`OMA.MDO4.CompactSectionRows.checkedRows` is the complement of
`ContactRectangleRows.cases`. Lean verifies its cardinality is 88.
The theorem `square_of_mem j hj` returns the same polynomial
identity as the original six-axis square. The theorem
`square_of_not_rectangle j hj` takes nonmembership in the rectangle
set directly. [Selected row interface](CompactSectionRows.lean)

The basis and value modules are generated without a cache or external
Python package. The selector derives the row list from the rectangle
certificate and presents the actual integer checks for just those
88 rows. The per-row recovery verifies the mass and degree box of
its stated factor. From the repository root, reproduce the three
checked-in generated files with the following command. [Generator](CompactSectionRows.py)

```sh
python -E -s -B -OO research/MDO4/CompactSectionRows.py research
```

The three generated files use 79,917 UTF-8 bytes with LF line endings.
With the handwritten recovery module the total is 81,899 bytes. The
previous six-axis entry, kernel, square, and directly imported batches
use 73,072 bytes under the same convention. These figures cover the
named modules and exclude their common prerequisites and any pruning
by standalone assembly.

With the earlier verified numerical declarations imported, fixed Lean
4.33.1 built the 88-row selection and factor checks in 82.18 seconds
wall time at a 3,998.6 MiB peak working set. The fully generated
modules contain their 176 checks for a cold build. The earlier
three-base check used approximately 81 seconds for row 0 and 92
seconds for row 11. The two new tests on row 0 accounted for 12.67
seconds of elaboration in the measured full numerical batch. The
comparison uses the scopes recorded in the respective benchmarks.
[Two-base benchmark](CompactSection.md) · [Three-base benchmark](SixKroneckerValue.md)
