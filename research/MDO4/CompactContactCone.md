# Checking the matching cone by support containment

For a list of imposed coordinates, write (S(x)) for the coordinates where
a feasible (x) is positive. Suppose every nonzero feasible (x) contains
the nonempty support (S(v)) of a proposed generator (v). Take the
minimum of (x_i/v_i) over (iin S(v)). Subtracting that positive
multiple of (v) preserves feasibility and makes at least one new
coordinate zero. Induction on the support size gives cone generation.
The argument applies to any finite list of linear inequalities in a real
submodule.
[Support induction](CompactContactConeSupport.lean)

For a cut, expand a feasible point using the previous generating family.
Every positively weighted summand has old support contained in the
point's old support. If the new coordinate is positive, some positively
weighted ray also has a positive new coordinate. If the new coordinate
is zero, use a neutral summand or an opposite-sign pair. A pair's old
support union determines a support that fits the point with its new
coordinate zero. The checker needs a post-cut support inside each such
union. The surviving rays are carried forward. This gives the witness
used by the support induction.
[Cut theorem and mask checks](CompactContactConeCertificate.lean)

All ten stages are determined by the starting basis and their new rays.
The generator checks 1,927 opposite-sign pairs. The largest absolute
integer coordinate is two, so each coordinate fits in a three-bit field
after shifting by two. The 526 ray occurrences use 192 distinct vectors.
The finite Lean data occupy 4,120 bytes, compared with 22,857 for the
original finite-data section. The replacement cone proof is about 31.2 KB
of Lean source, compared with 45.3 KB for the original generation module.
The stage checker and terminal-label module compiled in about 48 and 23
seconds respectively with the fixed Lean toolchain and their imports built.
[Generated data](CompactContactConeData.lean) · [Exact generator](CompactContactCone.py)

The forward entry in `BlockGapRelabel.lean` can import `CompactContactCone`
and use its `exists_negative_exceptional`, `movedExceptionalInt`, and
`movedExceptional_canonical_labels`. Both original relabeling conclusions
compiled with those replacements and used only `propext`, `Classical.choice`,
and `Quot.sound`. The same scope also admits packed
ordinary and exceptional coordinate tables, with exact equality to the
existing definitions. The two constant table bodies decrease from 1,260
source bytes to 308 bytes.
[Forward interface](CompactContactCone.lean) · [Gap coordinate masks](CompactContactConeCoordinates.lean)

```sh
python -E -s -B -OO CompactContactCone.py --lean /tmp/CompactContactConeData.lean
```
