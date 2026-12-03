# Recursive certificates for 77 six-axis signs

One exact checker proves strict positivity of 77 of the 106 canonical
six-axis matching polynomials on their genuine unitary budget. It
uses 67 proofs in the original coordinates and ten existing chamber
proofs with their factors reconstructed from the same registry.
Every proof includes the zero-coordinate boundaries. The primary
certificate file has 24,439 UTF-8 bytes.

```sh
python -E -s -S -B -OO RecursiveSectionSigns.py
```

The ten recovered chamber programs have 47,328 compact JSON bytes.
Together the sign data use 71,767 bytes.
They are generated from the four existing rational certificate files,
so the repository needs a single copy of the archived weights. The
export and replay commands check the compact form independently of
the original archived factor tables.

```sh
python -E -s -S -B -OO RecursiveSectionSigns.py --export-archive archive.json
python -E -s -S -B -OO RecursiveSectionSigns.py --archive archive.json
```

## Recovering the factors

Write \(Q_S\) for the signed matching polynomial on the indicated
physical axes, normalized by \(Q_S(0)=1\). If a factor \(F\) with
\(F(0)=1\) depends only on \(J\subsetneq S\), specialize the other
variables to zero. The complementary factor keeps constant term one,
so \(F\) divides \(Q_J\). Thus a single recursion tries the factors
already found on all proper faces, in their physical axis order,
and takes the exact residual quotient. A perfect power with constant
one is recovered from its lowest differing coefficient. In the
\(k\)-th power, the coefficient at the first unresolved monomial
is linear in the corresponding root coefficient, with multiplier \(k\).
The checker multiplies every resulting list of factors back to \(Q_S\).

Sixteen sections additionally divide out one small transmitted factor,
of 259 terms in total. These are the complete additional split inputs.

| Axes | Number of terms |
| --- | ---: |
| (3,4,9) | 5 |
| (3,7,9) | 5 |
| (0,1,3,6) | 5 |
| (3,4,7,9) | 8 |
| (3,7,9,12) | 9 |
| (3,4,5,6,7) | 20 |
| (3,4,5,8,9) | 13 |
| (3,4,7,8,9) | 13 |
| (3,4,7,9,12) | 12 |
| (3,7,8,9,10) | 19 |
| (7,8,9,10,11) | 24 |
| (3,4,5,6,7,9) | 25 |
| (3,4,5,7,8,9) | 21 |
| (3,4,7,8,9,10) | 25 |
| (3,4,7,8,11,12) | 24 |
| (3,7,8,9,10,12) | 31 |

The checker reads the 103 stored six-axis tables and computes
the three omitted pure-family tables from the complementary-minor
quartic. It reconstructs all lower coefficients by setting axes to
zero and checks agreement over every repeated physical restriction.
This gives 276 sections and also checks the stored four- and five-axis
tables against them. The factor construction needs no external
factorization library. [Global quartic](GaleMatchingPolynomial.py)

## Sign rule

For each normalized factor \(F\), the main rule checks that

\[
 R=F-\sum_i r_i x^{m_i} G_i
\]

has nonnegative coefficients, with positive rational weights \(r_i\).
Each \(G_i\) is one of the principal slacks, a DCF, DFF, CCF or CFF
cost bound, a normalized divisor of a certified proper section, or a
product of such generators. The checker verifies all axis orbits and
all divisor references. A divisor inherits its sign along the segment
from the origin inside the strict budget because the whole lower
polynomial is positive and the divisor equals one at the origin.
Thus each summand is nonnegative. A positive constant in \(R\) or
an unshifted strict generator gives \(F>0\), even on the coordinate
boundaries. Taking the product gives \(Q_S>0\).
[Cost inequalities](HoldenChambers.md) · [CFF](SixCrossedCosts.lean) ·
[Divisor sign](SectionFactorBudget.lean) · [Physical restriction](SectionEmbedding.lean)

The shared principal rule puts \(u=1-x_a\sum_b x_b>0\), with \(b\)
ranging over the other principal axes. In each monomial, the rule
multiplies by \((u+x_a\sum_b x_b)^{9-n}\), where \(n\) is the sum of
its exponents on those axes. The resulting expression has nonnegative
coefficients and a positive \(u^9\) coefficient. These checks need
no divisions by a coordinate. [Principal rule](PrincipalSectionPositivity.lean)

The data contain rational weights, primitive physical generators,
and split factors. They omit the full target factors and nonnegative
remainders. Numerical linear programming located weights for the
new rows. The checker replays their rational reconstructions with
exact fractions. Row 3 reuses the existing normalized
`HoldenSubface` certificate and its small products of guards.
[Row 3 source](HoldenSubface.json)

For the additional archive rows, a factor reference is a subset of
the reconstructed factors with their multiplicities. The replay checks
the full target product and every physical donor. It decodes each
branch and checks the coefficientwise remainder of
\(LF-\sum_i r_ix^{m_i}G_i\), where the left multiplier \(L\) has
constant one and nonnegative coefficients. Other cost generators and
order substitutions use the shared chamber sign rules. Row 75 has two
complementary weak orders. The other nine rows use the original
coordinates.
[Chamber rule](HoldenChambers.md) ·
[Original chart data](HoldenChambers.json) ·
[Crossed charts](HoldenChambersCrossed.json) ·
[Disjoint charts](HoldenChambersDisjoint.json) ·
[Additional charts](HoldenChambersExtra.json)

## Coverage and dependencies

The original-coordinate recursion starts from the constant empty
section. It proves 39 six-axis classes with no external lower signs,
using the cost inequalities above. Their numbered rows are

```
11 12 13 15 16 18 19 20 23 25 27 30 31 32 36 39 47 49 51
52 53 59 60 64 65 66 67 68 73 74 81 82 83 89 92 95 99
```

The two other supports are `(3,4,7,8,10,11)` and
`(3,4,7,8,11,12)`, outside the `SixSectionData` numbering.

All 77 signs follow from eight strict five-axis signs as input.
Their `FiveSectionData` row IDs are `0, 4, 7, 18, 19, 25, 37, 71`.
The finite dependency closure starts with just these inputs and the
empty section. Restricting a signed larger section also proves the
sign of its proper faces, since setting coefficients to zero preserves
the strict budget. [Five-axis input signs](FiveCompleteSigns.lean)

The original-coordinate program covers these 65 `SixSectionData` rows

```
3 11 12 13 14 15 16 18 19 20 23 25 27 29 30 31 32 33 34 36 37
39 40 43 44 47 48 49 50 51 52 53 55 56 59 60 64 65 66 67 68
69 70 71 73 74 76 77 78 79 80 81 82 83 84 86 89 90 92 93 94
95 98 99 100
```

It also proves the two pure supports above and includes all 39
classes from the first stage of `ContactBudgets`. The recovered
chamber programs cover rows `9, 17, 45, 54, 57, 58, 61, 62, 75, 85`.
Together the programs cover 62 of the 73 ordinary rows used by the
rectangle-based assembly. The eleven remaining ordinary rows are
`0, 4, 7, 8, 21, 22, 26, 35, 41, 42, 72`.
[Ordinary dispatcher](RectangleRemainderSigns.lean)

In Lean, the computed-remainder rule is already available as
`CompactChamberTable.expression_pos` after multiplying by a positive
common denominator. For the cofactor rule, the same program checks all
755 divisions from an eight-bit packed evaluation. The largest
intermediate absolute coefficient is 32. The Lean interface computes
a candidate by one integer division and applies the existing
factorization check to verify the resulting product over every
commutative ring. The audit checks the 112-term cofactor of five-axis
row 18, supplying only its two-term divisor. The complete recursive
sign registry has the standard-library replay above.
[Computed-remainder rule](CompactChamberTable.lean) ·
[Cofactor interface](RecursiveFactorValue.lean) ·
[Lean audit](RecursiveFactorValueAudit.lean)
