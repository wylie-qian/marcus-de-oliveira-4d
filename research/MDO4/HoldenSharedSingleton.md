# Two principal bounds with a common singleton

Consider the seven-contact support \(2143,3412,4321,1423,3142,4312\),
with positive coefficients \(a,b,c,y,d,e\). The singleton of coefficient
\(y\) satisfies the unitary DCF bound both with principal \(a\) and pair
\(e\), and with principal \(c\) and pair \(d\). For the first relation,
`principal_harmonic_star` gives
\[
a\left(b+c+\frac{ye}{y+e}\right)<1 .
\]
The second gives \(c(a+b+yd/(y+d))<1\). Define
\[
k=\frac a{1-a(b+c)},\qquad
l=\frac c{1-c(a+b)},\qquad p=\frac1y .
\]
The denominators are strictly positive. Symmetry permits \(a\ge c\).
Then \(k\ge l\) because their difference has numerator
\((a-c)(1-ac)\), and \(ac<1\). If \(p<k\) we have \(e<1/(k-p)\).
If \(p<l\) we also have \(d<1/(l-p)\).
The two restrictions come from relabeling and restricting the same unitary.
Lean also checks that the exchange of the two constrained principals preserves
both the budget and the matching polynomial. [Unitary restrictions and symmetry](SharedSingletonBudget.lean) · [Reciprocal inequalities](SharedReciprocal.lean)

## The ordered principal projection

Write \(A\ge B\ge C\) for the three principal coefficients in descending
order. Since \(a\ge c\), only the orders \(abc,acb,bac\) are needed.
When \(A\ge1\), put
\[
A=1+x,\qquad B=\frac{z_1+z_2}{A(1+z_1+2z_2)},\qquad
C=\frac{z_2}{A(1+z_1+2z_2)} .
\]
These formulas give all \(B\ge C>0\) with \(A(B+C)<1\), including
\(B=C\). When \(A<1\), the principal projection has \(A+B+C<2\).
Its closure in descending order has two boundary triangles away
from the origin. Their vertices in \((A,B,C)\) coordinates are
\[
\{(1,0,0),(1,1,0),(1,1/2,1/2)\},\qquad
\{(1,1,0),(1,1/2,1/2),(2/3,2/3,2/3)\}.
\]
They are the sections by \(A=1\) and \(A+B+C=2\), respectively.
Coning from the origin covers the interior, including ordering ties.
A point on the cone has coordinates
\((xv_1+z_1v_2+z_2v_3)/(1+x+z_1+z_2)\).
The third parameter is strictly positive in all three chambers. Lean proves
the ordered covering and composes it with the reciprocal ranges.
[Ordered covering](SharedPrincipal.lean) · [All 27 parameter charts](SharedSingletonCoordinates.lean) · [Principal projection](HoldenPrincipalProjection.md)

## The three reciprocal ranges

The remaining coordinates are parametrized by nonnegative \(r,s,t\).
Only finite points with all six original coefficients positive are
required.

| Range | \(p\) | \(e\) | \(d\) |
| --- | --- | --- | --- |
| \(p\ge k\) | \(k+r\) | \(s\) | \(t\) |
| \(l\le p<k\) | \((l+kr)/(1+r)\) | \((1+r)s/[(k-l)(1+s)]\) | \(t\) |
| \(0<p<l\) | \(l/(1+r)\) | \((1+r)s/[(k-l+kr)(1+s)]\) | \((1+r)t/[lr(1+t)]\) |

The middle interval is empty at \(k=l\). The first and middle rows
include the finite endpoints \(p=k,p=l\) as applicable. Substituting
\(y=1/p\) and the two crossed coefficients into the full matching
polynomial gives nonnegative coefficients after clearing positive
denominators on each of the 27 charts. On every allowed lower-dimensional
face of a chart, at least one of these coefficients multiplies a positive
monomial. Hence \(Q>0\) throughout the strict budget.

The verifier checks the stored rational maps by cross-multiplication
against the formulas above. It reconstructs their numerators and
denominators and checks strictness on all possible parameter supports.
Each integer polynomial uses packed exponent vectors with an explicit
bound guaranteeing that exponent addition cannot carry between variables.
[Standard-library verifier](HoldenSharedSingleton.py) · [Reduced chart maps](shared-singleton-maps.json)

## The eight coefficients in the Lean calculation

Each crossed degree is at most two. Write each crossed variable as
an amplitude times either \(t\) or \(t/(1+t)\), using \(s\) for the other
variable. Multiplication by the necessary factors \((1+t)^2,(1+s)^2\)
gives nine coefficients. The constant coefficient is the strictly positive
four-axis section on the same unitary. The other eight need only be
nonnegative. This reduces each sign calculation to the four parameters
\(x,z_1,z_2,r\). Lean checks which monomials survive when some of these
parameters vanish, and verifies the cross-multiplied rational formulas
against the original amplitudes. [Quadratic expansion](QuadraticParameter.lean) · [Constant and eight signs](SharedSingletonTail.lean) · [Parameter faces](SharedParameterSupport.lean) · [Rational formulas](SharedSingletonFormulas.lean)

The 27 chart proofs give `SixSharedSingleton.evaluate_pos` throughout the open unitary budget. The signed-square identity for row 5 then gives `SixSharedSingleton.budgetOn`. [Completed case](SixSharedSingleton.lean)

The following command reproduces the reduced tables, checks each factorization
against the original rational maps, and tests the 216 signs by exact integer
arithmetic. The optional python-flint package speeds up the same integer
operations. The degree box and the sum of absolute coefficients bound every
packed digit. [Generator](SharedSingletonData.py) · [Factorizations](shared-singleton-factors.json) · [Lean check for a chart](SharedSingletonChart.lean) · [Implication for the section](SharedSingletonSection.lean)

On the middle reciprocal interval the largest check has degree box
\((23,23,23,5)\), with 137 input terms. A 273-bit binary tree records which
consecutive term ranges to pair. At each merge the algorithm factors out the
coordinatewise minimum of the two exponent vectors. The kernel checks the
resulting tree against the ordered list of original coefficients and exponents,
then tests the signs by evaluating the factored expression. The degree and
coefficient bounds are checked on that same expression. [Factored evaluation](LaurentHorner.lean)

```sh
python -E -s -B -OO research/MDO4/SharedSingletonData.py /tmp/mdo4-shared --check-signs
```
