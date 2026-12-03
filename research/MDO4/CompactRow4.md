# A sum–product certificate for six-axis section 4

The axes are ((0,1,2,3,7,8)). Write the coordinates in pivot order as
((a,b,c,d,e,f)), where (a) belongs to axis 2, and put (s=b+c),
(p=bc), and (u=1-as). The signed section equals
((1+f),q(a,s,p,d,e,f)). The finite equality in `CompactRow4.value_eq`
checks this identity against the original section table.

The three genuine principal products imply (u>0) and the two star
inequalities (1-b(a+c)>0) and (1-c(a+b)>0). When all three principal
coefficients are below one, their sum is below two. Indeed, if the sum
were at least two, the three pair weights (a+b-c), (a+c-b), and
(b+c-a) would be nonnegative. Multiplying the respective genuine cost
bounds (A+Bge2	au), (A+Cge2	au), and (B+Cge2	au) by these
weights gives (aA+bB+cCge2	au), contradicting the strict budget.
The strict principal anchor is (u+(2a-1)p).

The same cost calculation compresses the budget to the axes
((2,3,7,8)) at ((a,d/u,e/u,f/u)). The DCF and DFF inequalities there
give the mixed generators, including the shifted DFF inequality. In the
large-pivot region the strict anchor is (u^5 q(a,0,0,d/u,e/u,f/u)).
It follows from the independent four-axis section 28 by orbit action 4.

`CompactRow4Data` checks the three cone identities with implicit
coefficientwise nonnegative remainders. For (a<1), it uses
(t=a/(1-a)), and multiplies the principal anchor by a further (1+t)
to give it the same clearing degree as the target. For (age1), it
uses (t=a-1), including the endpoint (t=0).

| Region | Nonzero monomial multipliers | Common denominator | Nonzero remainder coefficients |
| --- | ---: | ---: | ---: |
| (a,b,c<1) | 88 | 4 | 139 |
| (a<1, max(b,c)ge1) | 68 | 2 | 138 |
| (age1) | 102 | 12 | 346 |

`CompactRow4.evaluate_pos` is the original `PositiveOnBudget` statement
and applies to nonnegative input coordinates, including all zero faces.
Its polynomial anchor comes from four axes, so the five-axis rows 3
and 18 can use it as a face proof.

Run `python CompactRow4Generate.py .` from this directory to independently
reconstruct and check the rational certificates and regenerate
`CompactRow4Polynomial.lean` and `CompactRow4Data.lean`. Lean checks the
signs with the same bounded integer coefficient test used for row 22.
