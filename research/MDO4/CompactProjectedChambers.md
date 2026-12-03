# Checked donor expansion for projected section signs

The existing budget projection removes one of the two principal coefficients and divides each surviving nonprincipal coefficient by the positive slack `1 - x i * x j`. `CompactProjectedCosts.projectionSpec` takes the original checked atom, derives its monomials from its expression, and clears the denominator. It keeps the donor's strictness. The finite check verifies the two principal labels, the degree bound, independence of the removed coefficient, and the compatibility of the donor with the original axes.

`CompactProjectedCosts.projection_proof` applies the original atom at the projected point in the same unitary budget. The resulting sign carries over by multiplication by the positive denominator power. The three numbered batches give all nine original section signs. Rows 14 and 62 also expose the conditional proofs for their five-axis donors.

Run `python -B research/MDO4/CompactProjectedChambers.py` from the repository root to verify all generated sources. Pass `--write` to regenerate them.

The proof graph uses the new batches after replacing `CompactChamberProjected0`, `CompactChamberProjected1`, and `CompactChamberProjected2` by `CompactCheckedProjected0`, `CompactCheckedProjected1`, and `CompactCheckedProjected2`. Apply the replacements in `CompactChamberProjected`, `CompactFiveReuse1`, `CompactFiveReuse2`, and `RectangleRemainderSigns`. Rebuild `CompactOrdinarySigns` after compiling the providers so its compact five-axis wrappers use the new batch proofs.

| Module | Rows | Lean 4.33.1 seconds |
| --- | --- | ---: |
| `CompactProjectedCosts` | General projection | 24.89 |
| `CompactCheckedProjected0` | 14, 17, 29 | 42.27 |
| `CompactCheckedProjected1` | 30, 34, 45 | 41.77 |
| `CompactCheckedProjected2` | 50, 58, 62 | 47.54 |

The independent rectangle build reaches 12,702 local constants in 458 modules for H2 and 12,753 in 461 for the parent. Both original types check in Lean 4.33.1. Their axiom audit gives `propext`, `Classical.choice`, and `Quot.sound`. Both proof graphs use the new projected batches and the conditional proofs for rows 14 and 62.

The repository's `AssembleCandidate` packs the original entries to the following UTF-8 sizes with the shared section tree. The control includes the indexed product chambers at rows 54 and 57.

| Entry | Control | With projected batches | Bytes saved |
| --- | ---: | ---: | ---: |
| Remaining H2 | 2,813,529 | 2,749,595 | 63,934 |
| Four-dimensional parent | 2,857,004 | 2,793,070 | 63,934 |

The earlier packer snapshot gives the same 63,934-byte decrease. In that snapshot, the two product rows and the three projected batches together decrease the source sizes from 2,854,804 to 2,750,662 bytes for H2 and from 2,898,279 to 2,794,137 bytes for the parent.
