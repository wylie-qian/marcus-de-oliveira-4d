# Five-axis signs from shared six-axis sections

`CompactFiveSigns.evaluate_pos` proves all 73 strict five-axis signs
with the same statement as `FiveCompleteSigns.evaluate_pos`. Its
restricted interfaces `evaluate_sign_case` and `evaluate_order_case`
use the same row sets as the earlier restricted dispatchers.

For a zero-coordinate face, `CompactFiveProjection.positive_face`
inserts zero into the smaller coefficient vector and relabels the
unitary by the recorded physical symmetry. The budget is unchanged.
A finite integer check proves that the larger section on that face
equals the smaller section. This passes strict positivity to the
smaller section even when other coefficients also vanish.

The 48 direct signs and explicit small projections provide the base.
Two of those 48 now share the same upper section. Five-axis row 3 is
the face of six-axis row 4 obtained by deleting coordinate 3. For row
18, delete coordinate 0, interchange the first two surviving coordinates,
and apply physical symmetry 5. The kernel checks the axes and the entire
polynomial restriction in each case. Both use the closed-orthant sign for
the same genuine unitary budget. [Face proofs](CompactFiveBase.lean) ·
[Upper-section sign](SixPrincipalDFFCap.lean)

The fractional sign at row 37 is the sole additional seed. Its two
complementary threshold charts check the computed remainder of the
whole five-axis section. The remaining 24 signs come from 13 verified
six-axis sections. Eight of those six-axis proofs take only their
specified smaller signs as parameters. The three projection batches
construct these parameters before using them. In particular, the
six-axis row 57 proof uses five-axis rows 31 and 37 to supply row 43.

`CompactFiveReuse.py` checks the exact zero-coordinate restrictions
and regenerates the three projection batches. `CompactFiveFractional.py`
checks the exact remainders for the two threshold charts. Run both
without `--write` to check the committed sources.

`CompactFiveAudit.lean` verifies the old restricted row sets and
traverses the new proof's constants. It records the source spans of
the old and new declarations relative to the same six-axis proof
dependencies when `MDO4_COMPACT_FIVE_INVENTORY` is set. Pass that
directory to `CompactFiveMeasure.py` to measure the resulting
LF-normalized UTF-8 source lines.

| Five-axis proof selection | Additional declarations | Additional source bytes | Source bytes with common baseline |
| --- | ---: | ---: | ---: |
| Expanded dispatchers | 1,690 | 540,591 | 4,841,168 |
| Compact dispatchers | 482 | 120,974 | 4,421,551 |

The byte counts use one set of compiled dependencies for both selections.
When a dependency comes from a different checkout, pass its matching
source directory to `CompactFiveMeasure.py --sources`.

The independent projection, threshold, fractional and base modules
compile in 22.84, 21.34, 34.73 and 21.12 seconds in Lean 4.33.1.
The three projection batches take 55.10, 39.15 and 37.11 seconds.
The dispatcher takes 21.27 seconds and the audit takes 24.33 seconds.
`#print axioms` reports `propext`, `Classical.choice` and `Quot.sound`
for both `CompactFiveProjection.positive_face` and
`CompactFiveSigns.evaluate_pos`.

With the two face transfers and the finite curve parameter passed through
the contact-growth argument, the complete H2 source falls from 2,104,294 to
2,089,367 bytes. Its parent falls from 2,147,769 to 2,132,842 bytes.
The original entries reach 10,309 and 10,360 local constants, respectively,
and each reports the three axioms above. The entry for row 3 has no
`FiveGraphPrincipal` dependency. The two-singleton proof still uses the
coefficient inequalities from `FivePrincipalBernstein`. Both full sources
are above the registry's 524,288-byte limit. [Curve parameter](AffineCurveDensity.md) ·
[Original entry checks](OriginalEntries.md)
