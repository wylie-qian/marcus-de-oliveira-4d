# Five support classes from shared DCF and DFF budgets

The seven-contact supports \((0,1,3,7,9,10)\), \((0,1,3,8,9,10)\)
and \((0,1,3,9,10,12)\), in the zero-based contact order, differ only
in the additional crossed coefficient \(r\). The same three charts
and polynomial comparison prove support for every four-dimensional
unitary. Splitting the last chart also gives the high-region bound
for \((0,1,2,3,7,8)\) and \((0,1,3,9,10,11)\).
[Remaining setup](ContactBudgets.md) · [Exact checker](HoldenDFFChambers.py)

## Projecting both budgets onto one principal term

Let \(a,b\) be the two principal coefficients. The distinguished one is
\(a\) on \(C_{12,12}\). Its singleton and two compatible crossed masses
are \(B_{11},C_{13,14},C_{13,23}\). Their roots are \(B,F,G\), and the
root of the distinguished principal mass is \(A\).
The existing inequalities give
\[
\tau\le A(B+F),\qquad 2\tau\le A^2+2A(F+G)+2FG .
\]
Under a strict violation budget, the principal projection gives
\(u=1-ab>0\) and deletes \(b\), while dividing the remaining coefficients
by \(u\). Write \(y,z,w\) for the enlarged coefficients of \(B^2,F^2,G^2\).
The original ordinary coefficients are \(uy,uz,uw\). We leave \(r\)
in the original scale. Deleting it can only decrease the cost.
[Matrix inequalities](HoldenTriples.md) · [Principal projection](HoldenTwoPrincipals.md)

By weighted Cauchy–Schwarz the DCF inequality implies
\(y+z-ayz>0\). Indeed, if \(a\ge 1/y+1/z\), then
\(aA^2+yB^2+zF^2\ge 2A(B+F)\). The DFF estimate likewise gives
\[
(1+z)(1+w)+a(1-zw)>0.
\]
A nonpositive value would give \(1/a+1/(1+z)+1/(1+w)\le1\).
Then \(aA^2+zF^2+wG^2\ge(A+F+G)^2-F^2-G^2\), again ruling out
the strict budget. [Reciprocal cost bounds](HoldenTwoPrincipals.md)

Under the harmonic parametrization of the DCF bound, the small
principal charts and the chart with the other principal coefficient
at least one have nonnegative coefficients and a positive term
on every permitted boundary. The checker reuses the existing
harmonic and principal transformations for these charts.
[Harmonic charts](HoldenHarmonicProjection.md)

## The three charts for the distinguished large principal coefficient

Let \(a=1+s\), \(b=t/[a(1+t)]\), \(u=1/(1+t)\), with \(s\ge0,t>0\).
The following table uses the variables \(y,z,w\) in the enlarged
budget. A free coefficient stays positive.

| Region for \(z\) | \(z\) | \(y\) | \(w\) |
| --- | --- | --- | --- |
| \(0<z\le1/a\) | \(1/[a(1+v)]\) | free | free |
| \(1/a<z,\ (a-1)z\le1\) | \((a+v)/[a(s+v)]\) | \((a+v)/[a(1+\eta)]\) | free |
| \((a-1)z>1\) | \((1+\lambda)/s\) | \((1+\lambda)/[(1+a\lambda)(1+\eta)]\) | \((a^2+\lambda)/[s\lambda(1+\omega)]\) |

Here \(v\ge0\) in the first two rows, \(s+v>0\) in the second row
and \(\eta>0\) wherever used. In the last row \(s,\lambda,\omega>0\).
The table covers \(a=1\) through its first two rows. In the middle
row \(v=1/(az-1)-s\), and in the last row \(\lambda=sz-1\).
In both rows the DCF bound is \(y<z/(az-1)\). The DFF bound
in the last row is \(w<(1+a+z)/(sz-1)\).

In the first two charts, the transformed matching polynomial has
nonnegative coefficients after clearing positive denominators.
The checker verifies that a positive monomial survives when \(s\)
or \(v\) vanishes, or both can vanish. Thus the positivity is strict
on the included boundaries. In the last chart let \(P(r)\) be the
cleared polynomial with the additional coefficient \(r\). For all
three supports the following exact difference has nonnegative
coefficients:
\[
P(r)-(1+r)P(0).
\]
Setting \(r=0\) leaves the original \(uy,uz,uw\) fixed and stays
in the strict unitary budget. Thus \(P(0)>0\) by the five-axis
case \((0,1,3,9,10)\). This proves \(P(r)>0\) in the last chart.
[Five-axis positivity](HoldenTwoPrincipals.md)

## The three-principal class

On \((0,1,2,3,7,8)\) the distinguished principal axis is 2. Relabeling
the row and column indices by \(1\mapsto1,2\mapsto4,3\mapsto2,4\mapsto3\)
sends \((0,3,9,10)\) to \((2,3,7,8)\) and preserves the exceptional
direction. This gives the same DCF and DFF bounds. Write \(b_1,b_2\) for
the other principal coefficients and \(a\) for the distinguished
coefficient. Delete the other principals at the cost of dividing by
\(u=1-a(b_1+b_2)>0\). For \(a=1+s\) the three charts still apply, with
\(b_i=t_i/[a(1+t_1+t_2)]\) and \(u=1/(1+t_1+t_2)\). The harmonic
chart calculation covers the small region and the other two large
regions. The first two DFF charts again have nonnegative coefficients
and a positive term on every included boundary.

In the high DFF chart the coefficient \(P_0\) of \(\omega^0\) is
the only coefficient in \(\omega\) that needs a further subdivision.
On this boundary, the three-axis DFF spectral factor
\[
\Psi=(a^2+a+1)(z+w)+a+1-(2a^2-a-1)zw
\]
satisfies \(\Psi=a(a-\lambda)^2/\lambda\). This identifies the split at
\(\lambda=a\). In \(P_0\) substitute \(\lambda=a/(1+v)\) for
\(0<\lambda\le a\), or \(\lambda=a(1+v)\) for \(\lambda\ge a\), with
\(v\ge0\). The checker clears the positive denominator in the first
substitution and verifies that both resulting polynomials have
nonnegative coefficients and a positive term of degree zero in \(v\).
Thus \(P_0>0\) on the whole high chart. The higher coefficients in
\(\omega\) are already nonnegative, so the full polynomial is positive.

## Two DCF bounds sharing one singleton

For \((0,1,3,9,10,11)\), the principal coefficients \(a,b\) belong
to axes 0 and 1 and the singleton coefficient \(c\) belongs to axis 3.
Relabeling by \(1\mapsto1,2\mapsto3,3\mapsto4,4\mapsto2\) preserves the
exceptional direction and sends the DCF triple \((0,3,9)\) to
\((1,3,11)\). Projecting out the other principal block in each bound
gives the same slack \(u=1-ab>0\). Write \(p=u/c\), and let \(z,r\) be
the crossed coefficients on axes 9 and 11 divided by \(u\). The two
DCF bounds give
\[
(a-p)z<1,\qquad (b-p)r<1 .
\]
The high chart at \(a\ge1\) and \((a-1)z>1\) passes the split test just
proved, with axis 11 free. The remaining charts use these two reciprocal
bounds. The coefficient on axis 10 stays free in each of them.

Write \(m\ge n\) for the ordered principal coefficients. If \(m\ge1\),
use \(m=1+s\), \(n=t/[m(1+t)]\). If both coefficients are at most one,
use \(m=1/(1+s)\), \(n=m/(1+t)\), with \(s,t\ge0\), \(s+t>0\).
Let \(x,x'\) be the crossed coefficients divided by \(u\), in order of
the corresponding principal coefficients \(m,n\). On both small-principal
orders and on \(b\ge1\), use the following three charts.

| Range | \(p\) | \(x\) | \(x'\) |
| --- | --- | --- | --- |
| \(p\ge m\) | \(m+v\) if \(b\ge1\), \(m(1+v)\) in the small charts | free | free |
| \(n\le p<m\) | \((n+mv)/(1+v)\) | \(1/[(m-p)(1+\xi)]\) | free |
| \(0<p<n\) | \(n/(1+v)\) | \(1/[(m-p)(1+\xi)]\) | \(1/[(n-p)(1+\xi')]\) |

Here \(v\ge0\) in the first two rows and \(v>0\) in the third.
The variables \(\xi,\xi'\) for the strict bounds are positive. When
\(a\ge1\) in the remaining region \((a-1)z\le1\), take \(m=a\), \(n=b\)
and \(x=z\). For \(p\ge1\), use \(p=1+v\) and \(x=1/(s+\xi)\) with
\(\xi\ge0\) and \(s+\xi>0\), with \(x'\) free. For \(n\le p<1\), use the
middle row with \(p=(n+v)/(1+v)\). For \(0<p<n\), use the last row.
When \(p<1\) the strict bound on \(x\) from DCF implies \(s x<1\)
since \(a-p>s\).

The checker substitutes the original coefficients \(c=u/p\), \(ux\),
and \(ux'\). In all twelve resulting charts, the cleared polynomial
has nonnegative coefficients and a positive term on each permitted
boundary. The high-chart split completes the strict positivity test.

The checker reconstructs each restriction from the 5,005 points of
its degree-nine interpolation grid, or accepts the restrictions
already computed by the general contact-budget checker. It makes
the substitutions and coefficient comparisons in integer arithmetic.

```sh
python -E -s -B -OO HoldenDFFChambers.py
```
