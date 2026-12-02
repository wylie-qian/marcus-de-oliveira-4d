# Shared positive factors for section 5

Section 5, numbered from zero, has six positive coefficients. Two restrictions from the same unitary constrain the singleton and its two crossed pairs. The original proof covers their strict budget by 27 rational charts. In each chart the constant crossed coefficient is the positive four-axis section. The eight remaining coefficients must be nonnegative. [Budget inequalities](SharedSingletonBudget.lean) · [Chart domains](HoldenSharedSingleton.md) · [Original strict sign](SixSharedSingleton.lean)

Across the charts, the six rational coordinates use 66 distinct positive factors containing 845 monomials. The compact forms store these factors once. For each coordinate, the kernel checks the numerator and denominator against the original chart formula. It checks that the denominator factors are positive on every allowed parameter face. Finally, it verifies the signs of the eight cleared coefficients by bounded integer evaluation. The middle reciprocal interval uses a Horner expression whose monomials are checked against the original list. [Common checker](CompactSharedCharts.lean) · [Factor table](CompactSharedFactors.lean) · [Horner equality](LaurentHorner.lean)

The 27 original map modules and 27 sign modules occupy 188,048 UTF-8 bytes with LF endings. The replacement dictionary and 27 chart modules occupy 57,113 bytes, plus 4,365 bytes of shared lemmas. Both representations use the same underlying chart-domain theorems. The fixed Lean kernel checked the 162 coordinate identities and 216 signs in separate chart modules. A further check rebuilt the strict sign and the unitary budget for section 5 with these modules, checked both original types, and collected the axioms of all 29 public results. Their union is `propext`, `Classical.choice` and `Quot.sound`. One trial combining all chart modules in a single Lean process reached its local memory limit before finishing. [Section proof](CompactSharedSection.lean) · [Generator](CompactSharedCharts.py) · [Type and axiom checks](CheckSharedCharts.py)

Run the commands below from the repository root with the pinned environment. The first writes the generated sources to an empty output directory. The second independently regenerates the data in a temporary directory, compiles each chart against an existing build of the research prerequisites, and checks the original statements. With `--checked-build PATH`, it first matches every generated source against the existing chart build and then rechecks the section and its axioms.

```sh
python -E -s -B -OO research/MDO4/CompactSharedCharts.py /tmp/mdo4-section5 --section
python -E -s -B -OO research/MDO4/CheckSharedCharts.py "$MDO4_BUILD"
```
