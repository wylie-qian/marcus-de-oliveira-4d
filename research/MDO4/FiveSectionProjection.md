# Two projected five-axis budgets

The signed sparse table in row \(71\), with axes \((3,4,7,9,12)\), is
the product of the two factors from the two-singleton proof.
The two-singleton and one-crossed-pair budget makes the signed
three-axis factor positive after dropping the other two costs.
The five-axis factorization adds only nonnegative multiples and a
squared difference to this positive contribution.
[Two-singleton identities](HoldenTwoSingletons.md)

Row \(7\), with axes \((0,1,3,4,9)\), uses the same three-axis factor
twice. Write \(a,b\) for the principal coefficients and \(u=1-ab\).
The principal product bound gives \(u>0\) and permits division of
the three other coefficients by \(u\) after removing the second
principal axis. The resulting projected budget stays strict.
The matching polynomial is then positive either by its explicit
nonnegative terms or by comparison to the four-axis factor on \(b=0\).
[Principal compression and factor identities](HoldenTwoPrincipals.md)

Lean checks the two factorizations against their sparse coefficient
tables, and proves positivity for the original unitary costs.
`FiveSectionProjection.evaluate_pos` covers both rows, including
the cases with zero ordinary coordinates.
[Lean proof](FiveSectionProjection.lean)
