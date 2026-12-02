# Computed remainders for the straight chamber rows

Each of the 25 six-axis rows in `SixChamberStraight` has a cone
certificate for one factor \(F\). Its other factors have positive
constant and nonnegative coefficients. Write \(P\) for their product
and \(q\) for the original section. The old identity has the form

\[
mF=R+\sum_i w_i g_i,\qquad q=PF,
\]

where \(R\) has nonnegative integer coefficients. With \(a=R(0)\),
the new certificate checks

\[
m q - P\sum_i w_i g_i - a
\]

directly. This expression has nonnegative coefficients since it equals
\(PR-a\), and \(P(0)=1\) in these rows. The kernel check needs the
original section table, the weights, the small factors of \(P\), and
the cost generators. The expanded factor \(F\), the expanded remainder,
and a kernel check of the factorization can all be dropped. A positive
\(a\) or a strictly positive weighted generator gives the strict sign.

`CompactChamberTable.section_pos` verifies this construction for any
section table and finite collection of generators. It uses the shared
packed sign test in `CompactChamberCertificate`. The generators retain
their genuine unitary budget hypotheses, and the result holds with all
nonnegative section coefficients. `CompactChamberStraight.evaluate_pos`
has the same row membership and positivity statement as the expanded
dispatcher. It supplies row 76 using the short factored weights in
`CompactChamber76`.

The affected Lean sources occupy 136,545 UTF-8 bytes including both
generic modules, compared with 567,701 bytes for the expanded
dispatcher and its four batches. With a fixed dictionary from the
original sparse table encoder, the raw table payload unique to these
proofs occupies 5,851 bytes instead of 20,948 bytes. This table measure
excludes data already shared by other modules, Lean proof text, and the
expanded weighted lists. The 16 rows with several factors use at most
32,400 bits per packed coefficient test.

The generator reconstructs the section factorization, checks the
new full-section remainder with exact integers, and compares the
generated Lean sources with the checked-in files.

```sh
python -E -s -B -OO CompactChamberStraight.py --measure
```

The generic table theorem, the four numbered batches, and the
dispatcher compile in the fixed Lean 4.33.1 environment. The
dispatcher has a definitionally equal row set and its proof depends on
the shared section data and packed sign checker. Its axiom audit reports
`propext`, `Classical.choice`, and `Quot.sound`.
