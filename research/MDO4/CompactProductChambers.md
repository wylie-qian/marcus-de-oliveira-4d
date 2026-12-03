# Indexed products in the crossed and disjoint chambers

The six-axis chambers at rows 54 and 57 use 78 and 53 polynomials in their nonnegative residual certificates. These polynomials come from 32 and 33 atoms, respectively. `CompactGeneratorProducts.section_pos` certifies each atom once and obtains every product from its list of atom indices. The checker verifies the compatibility of the atoms with the physical axes, the exact residual, and the strict anchor. Its conclusion is `PositiveOnBudget` for the original section polynomial.

`CompactBudgetCosts` obtains the explicit CFF and shifted or disjoint harmonic polynomials by expanding their small arithmetic expressions. The proofs transport the strict unitary budget with `SectionEmbedding.restrict_budget` and invoke `SixCrossedCosts` or `SixDisjointCosts`. `CompactCoefficientExpressions.value_terms` verifies expansion over every commutative ring.

To reproduce and check the generated source, run `python -B research/MDO4/CompactProductChambers.py` from the repository root. Pass `--write` to regenerate the two Lean files. `CompactProductCrossed54.row54_pos` is the crossed entry. `CompactProductDisjoint57.row57_pos_of_lower` accepts the positive five-axis sections 31 and 37. The ordinary dispatcher also has `CompactProductDisjoint57.row57_pos` for use with the five-axis proof substitution.

| Module using the chamber | Replacement |
| --- | --- |
| `CompactChamberSigns` | `CompactChamberCrossed54` and `CompactChamberDisjoint57` become `CompactProductCrossed54` and `CompactProductDisjoint57` |
| `CompactFiveReuse0` | Use `CompactProductCrossed54.row54_pos` in `high54` |
| `CompactFiveReuse1` | Use `CompactProductDisjoint57.row57_pos_of_lower` in `high57` |
| `RectangleRemainderSigns` | Apply both namespace replacements to the crossed leaf and the substituted disjoint leaf |

Rebuild `CompactOrdinarySigns` after redirecting its providers so the copied conditional proofs use the same atoms as the direct rectangle and five-axis calls.

## Verification

The two generated modules took 32.48 and 32.15 seconds to check in Lean 4.33.1. The independent rectangle build with both replacements reaches 13,095 local constants in 457 modules for H2 and 13,146 in 460 for the parent. Every referenced constant resolves. Both original proposition types check with axioms `propext`, `Classical.choice`, and `Quot.sound`.

Assembling the checked proof graphs with the repository's `AssembleCandidate` and shared section trees gives these UTF-8 sizes. The control is the rectangle build with the 45 checked generator rows.

| Entry | Control | Row 54 | Rows 54 and 57 | Total bytes saved |
| --- | ---: | ---: | ---: | ---: |
| Remaining H2 | 2,854,804 | 2,835,998 | 2,814,596 | 40,208 |
| Four-dimensional parent | 2,898,279 | 2,879,473 | 2,858,071 | 40,208 |
