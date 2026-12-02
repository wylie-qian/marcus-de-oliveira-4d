# Checked generators for the ordinary budget signs

`CheckedGenerator axes` records an expression, its strictness, and its
sign under the unitary budget for `axes`. The closed check verifies the
physical coordinates of the generators and the coefficient certificate.
For a face lift, equality of the relabeled axes also proves injectivity
of the face map. The sign of its donor is a separate proof argument.

A row lists its generator descriptions once. The descriptions supply
the expressions and strictness flags to the existing remainder check.
The row supplies donor proofs in the order of the descriptions. The
shared proof handles multiplication of generators and addition of a
coefficientwise nonnegative table. The generator descriptions and the
coefficient check are independent of the donor proof terms.

The four straight batches cover 24 sections. The six proper-face
batches cover 21 sections. The straight proofs at rows 43, 84 and 91
keep their interfaces with a lower sign as a parameter. The factored
certificate for row 76 also continues to supply its own sign.

```sh
python -E -s -B -OO CompactCheckedRows.py --all
```

Regeneration verifies the original section coefficients with exact
integer arithmetic. The ten numbered batches occupy 123,833 UTF-8
bytes. With the shared checker, they occupy 132,577 bytes compared
with 190,544 for the previous batches.

| Fixed Lean 4.33.1 module | Seconds in order |
| --- | --- |
| Shared checker | 23.48 |
| Straight batches 0–3 | 65.69, 45.59, 40.97, 54.70 |
| Proper-face batches 0–5 | 51.46, 46.73, 37.24, 40.68, 40.53, 30.56 |

The four-row `CompactCheckedStraight1` trial reduces the full packed H2
source from 3,107,725 to 3,099,452 bytes. The unique packed polynomial
data remain 83,035 bytes. The trial includes the shared checker and
passes the original type and axiom audit in Lean 4.33.1.

Replacing all 45 signs in the same isolated build gives the following
source sizes. The 45 numerical certificates agree byte for byte with
their predecessors, and the 83,035 bytes of unique packed data are
shared by both builds.

| Original entry | Previous packed source | Packed source with checked generators |
| --- | ---: | ---: |
| Remaining H2 | 3,107,725 | 3,035,921 |
| Four-dimensional parent | 3,151,200 | 3,079,396 |

The original types check in the isolated modular build. Its complete
proof audit reports `propext`, `Classical.choice`, and `Quot.sound` for
both entries. The source pack contains 71,804 fewer UTF-8 bytes per entry.

The isolated build changes the numbered
batch references in `CompactChamberStraight` and `CompactChamberFace`.
The three conditional straight references in `CompactFiveReuse2` use
the corresponding new batches. The source inventories for flattening
then come from the resulting checked proof.

## Rectangle build

`CompactCheckedRectangle.py` prepares an independent build from the
rectangle entry at `66535f99f6`. It rewrites the two numbered batch
dispatchers, the three conditional donors in `CompactFiveReuse2`, and
the 34 chamber references in `RectangleRemainderSigns`. The donor from
row 91 still supplies a five-axis face.

```sh
python CompactCheckedRectangle.py baseline/MDO4 overlay/MDO4 --map overlay/replacements.json
```

After checking the new module proofs, export the original entry
inventories using `OriginalDependencies.lean` and generate
`overlay/ordinary-footprint` using `CompactOrdinaryAudit.lean`. Run
the command with `--export overlay/pure-source` to require all 37
checked targets in both proof closures and to write their early and
late declaration lists. The name map records both the assembled
theorem names and the names used in the pure source.

The checked build has 13,310 local declarations for H2 and 13,361
for the parent. The original types and their three axiom dependencies
were verified in Lean 4.33.1. With the same coefficient tree and packed
tables on both sides, the source sizes are:

| Rectangle entry | Prior source bytes | Source bytes with checked generators |
| --- | ---: | ---: |
| Remaining H2 | 2,916,355 | 2,854,804 |
| Four-dimensional parent | 2,959,830 | 2,898,279 |

Each entry saves 61,551 UTF-8 bytes. Both builds use 30,169 bytes
of unique packed polynomial tables.
