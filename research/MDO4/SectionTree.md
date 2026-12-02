# Shared coefficients of the matching sections

The four-, five- and six-axis matching factors have individual degree at most three. For each prefix of an exponent vector, store the four possible next exponents as an ordered node. Identical suffix polynomials at the same depth share one node. A zero pointer denotes the zero polynomial. Leaves store signed coefficients. Visiting children in order recovers the lexicographic term lists required by the section proofs. [Lean decoder](SectionTree.lean) · [Generator and integer check](SectionTree.py)

The source tables contain 3,197 terms on 40 four-axis sections, 15,621 on 73 five-axis sections and 57,691 on 103 six-axis sections. There are 675, 1,683, 1,639, 873, 341 and 103 distinct internal nodes at successive depths. The generated Lean dictionary occupies 56,564 bytes. The generator compares every reconstructed ordered list with the original and checks that the coefficients agree under all 24 physical relabelings, including zero entries. The 76,509 terms occupy 3,465 nonzero monomial orbits.

The pinned Lean kernel checks a separate equality of ordered term lists for each of the 216 rows. Every comparison has exactly `propext` and `Quot.sound` in its axiom report. On the complete candidates using the fifteen matching rectangles, changing the three section families to this representation saves 69,194 bytes per target after the other sparse tables are packed. [Original section data](SixSectionData.lean) · [Full entry results](OriginalEntries.md)

To regenerate the dictionary and all 216 checks in a preserved proof build, run the following commands from the repository root. `BUILD` is an absolute path to the build produced by `OriginalEntries.py --build`, and `OMA_FC` is the pinned formal-conjectures checkout. The scripts require only the Python standard library.

```sh
python -E -s -B -OO research/MDO4/SectionTree.py "$BUILD/MDO4" --audit
cp research/MDO4/SectionTree.lean "$BUILD/MDO4/SectionTree.lean"
(
  cd "$OMA_FC" || exit 1
  export LEAN_PATH="$BUILD"
  for src in "$BUILD/MDO4/SectionTree.lean" "$BUILD/MDO4/SectionTreeData.lean" "$BUILD"/MDO4/SectionTreeCheck*From*.lean; do
    lake env lean --root="$BUILD" -o "${src%.lean}.olean" "$src" || exit 1
  done
)
```
