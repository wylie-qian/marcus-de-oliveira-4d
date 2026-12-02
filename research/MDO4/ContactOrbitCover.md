# Canonical support orbits

The twenty-four actions on the thirteen ordinary block axes meet each
support orbit at exactly one of the 552 listed representatives. Four,
five, and six positive axes have 51, 81, and 106 representatives,
respectively. [Lean enumeration](ContactOrbitCover.lean)

The code of a support \(S\) is \(\sum_{i\in S}2^{12-i}\). Of two
different supports of the same size, the one containing the first axis
where membership differs has the lexicographically lower increasing
tuple and the larger code. The Lean theorem
`mask_lt_iff_first_difference` verifies the bit order. For each listed
representative the kernel checks that its code is maximal among the
twenty-four images.

Taking the bitwise union of those images sets all 8192 support-code
positions. The inverse and composition checks transfer this coverage
to a map from each support to its representative and prove uniqueness.
For the budget target, use `representativesUpTo 6` and
`representative_cover_upTo 6` with
`BudgetSymmetry.canonical_budget_support_of_representatives`.
[Budget transport](BudgetSymmetry.lean)

The following comparison can be run from this directory. It uses the
actions in the existing Python classification and compares every
representative with the Lean data.
[Python classification](ContactBudgets.py)

```python
from ast import literal_eval
from itertools import combinations
from pathlib import Path
import re

from HoldenTriples import transpose_action
from IsoclinicGlobalClassical import certificate_data

indices, directions, pencils, shift, even_actions = certificate_data()
mirror = transpose_action(indices, directions, pencils, shift)
actions = even_actions + [tuple(mirror[i] for i in g) for g in even_actions]
axis_source = Path("ContactOrbitData.lean").read_text(encoding="utf-8")
axis_data = axis_source.split("def axisTable", 1)[1].split("set_option", 1)[0]
lean_actions = [tuple(map(int, row.split(",")))
                for row in re.findall(r"!\[([0-9, ]+)\]", axis_data)]
assert len(lean_actions) == len(actions) == len(set(actions)) == 24
assert set(lean_actions) == set(actions)

source = Path("ContactOrbitCover.lean").read_text(encoding="utf-8")
rows = source.split("private def representativeRows", 1)[1].split(":=", 1)[1]
rows = literal_eval(rows.split("private def representativeMasks", 1)[0].strip())
for size, row in enumerate(rows):
    reps = sorted({min(tuple(sorted(g[i] for i in S)) for g in actions)
                   for S in combinations(range(13), size)})
    assert row == [sum(1 << (12 - i) for i in S) for S in reps]
assert len(rows) == 14
print([len(row) for row in rows])
```
