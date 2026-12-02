# Shared chart bounds for section 96

The Lean entry `CompactTail96.budgetOn` uses the existing five exact sign
checks with a single coefficient envelope per chart. The five extrapolators
have radial weights (inom5k-inom jk), with (1le kle5). Their
pointwise maximum for (0le jle5) is ((10,10,10,9,6,0)). Multiplying
that envelope by the absolute source coefficients and the factor heights
bounds all five denominator-cleared expressions. The original bit widths
remain sufficient. For the largest ordinary-axis degree in chart 3, the
source terms satisfy (e_0+e_1+e_5le6), giving degree at most 26 instead
of the independent-coordinate estimate 28.
[Common metadata proof](CompactTail96Bounds.lean) · [Budget theorem](CompactTail96.lean)

In the fixed Lean 4.33.1 build, the individual bounds module took about
502 seconds. The shared bounds module took 44 seconds with its algebraic
metadata lemmas available. The entry was also checked separately, with
axioms `propext`, `Classical.choice`, and `Quot.sound`. The shared proof adds
about 9 KB of Lean source when substituted for the original bounds and
combination modules.

An independent integer replay separates the three crossed chart parameters.
Each capped parameter contributes (u^e(1+u)^{2-e}), so binomial
coefficients combine the same singleton blocks for all five tests. The
largest packed integer is 92,407 bits in 1,856 slots. The 675 comparisons
and all metadata checks take about 0.13 seconds in Python. The Lean entry
continues to use the verified grouped and interpolation sign proofs.
[Exact replay](CompactTail96.py)

The same script can generate replacement chart source using the shared
sparse term encoder. The generated module occupies 2,960 bytes, compared
with 7,757 for the original, and retains the four public declarations.
All 60 chart factor tables, the degree boxes, and the bit widths were
compared in the fixed Lean kernel.

```sh
python -E -s -B -OO CompactTail96.py --chart-source /tmp/SixRow96ChartsData.lean
```
