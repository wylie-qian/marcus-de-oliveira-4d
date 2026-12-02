# Mixed principal, singleton and crossed-pair charts

Consider the six ordinary axes \((0,1,3,4,9,11)\), with
positive coefficients \(a,b,c,d,e,f\) on the normalized exceptional
gap. Write \(\tau=-\mathbb E_U e_+/2>0\).
Under a strict failure budget, the principal block product bound
gives \(u=1-ab>0\). Use projected coefficients
\((C,D,E,F)=(c,d,e,f)/u\).
The principal cost projection keeps the budget strict after removing
either principal term and dividing the four other costs by \(u\).
When \(a\) is retained, DCF and CCF give the two shifted
CCF polynomials. When \(b\) is retained, DCF gives the cap on \(F\).
Explicitly,
\[
T(D,C+a,E)>0,\qquad T(C,D+a,E)>0,\qquad C+F-bCF>0,
\quad T(X,Y,Z)=(1+X)(1+Y)+Z(1-XY).
\]
The underlying DCF labels are \((0,3,9),(0,4,9),(1,3,11)\).
[Projection](HoldenPrincipalProjection.md) · [Clipping and CCF](HoldenFourAxes.md)

The checker proves \(Q>0\) on the following regions of the strict
budget. Together they leave the region
\(C\ge2,\ D<C,\ E>1+1/(C+a)\) to the complementary checker.
Let \(\rho(t)=t/(1+t)\), ranging over \([0,1)\).

## Central singleton at most one

With \(C=\rho(t)<1\), put \(L=C+a\) and split \(DL<1\), \(DL=1\),
and \(DL>1\). The first two use \(D=\rho(v)/L\) and \(D=1/L\)
respectively, with \(E\) free. The last uses
\[
D=(1+v)/L,\qquad E=(1+D)(1+L)\rho(r)/v
\]
with \(v>0\). It spans the interval allowed by \(T(D,L,E)>0\).
Here \(F=w\) is free. The four principal charts cover the small
square, partitioned by order, and the two large chambers.
The small charts are \((a,b)=(x+y,y)/(1+x+y)\) and their swap.
The large charts are \(a=1+x,\ b=\rho(y)/a\) and their swap.
This gives twelve charts. At \(C=1\) the strict CCF inequality
persists as \(C\) tends to one from below. In these charts the
crossed deletion leaves every clearing factor unchanged, so
\(Q(a,b,uC,uD,uE,uF)\ge Q(a,b,uC,uD,uE,0)>0\) also at the limit.

## Early crossed coefficient

Suppose \(C>1\) and \(E\le(1+C+a)/(C+a)\), with equality included.
Use \(E=(1+C+a)\rho(v)/(C+a)\) or the endpoint directly, and allow
\(D\) to vary freely. The principal charts are \(a=\rho(x),b=\rho(y)\),
\(a=1+x,b=\rho(y)/a\), and \(b=1+y,a=\rho(x)/b\).
For the first two, the intervals \(bC<1, bC=1, bC>1\) use
\(C=(b+t)/(b(1+t)),1/b,(1+t)/b\), respectively.
In the third, use \(C=1+t\) and \(bC>1\).
Use \(F=w\) for \(bC\le1\), and \(F=C\rho(w)/(bC-1)\) otherwise.
This gives fourteen charts.

## Ordered singletons and the middle interval

For any \(C>1\), if \(D\ge C\) use \(D=C+t\) and
\(E=(1+D)(1+C+a)\rho(r)/(D(C+a)-1)\).
The denominator is positive and the parametrization covers the
CCF bound. In particular \(D=C\) corresponds to \(t=0\).
If \(1<C<2,\ D<C\) and
\[
1+1/(C+a)<E\le1+1/C ,
\]
use \(D=C\rho(r)\) and
\(E=1+1/(C+a)+a\rho(t)/(C(C+a))\), with the upper endpoint
also used directly.
The eight choices of \(a,b\) in both parts are given below.
The continuous \(C\) parameter is \(C=1+v\) in the first part
and \(C=1+\rho(v)\) in the second.

| Range of \(a\) | Choices for \(b\) |
| --- | --- |
| \(a<1\), using \(a=\rho(x)\) | \(\rho(y)/C,\ 1/C,\ (1+Cy)/(C(1+y))\) |
| \(b\ge1\) | \(b=1+y\), with \(a=\rho(x)/b\) |
| \(1\le a<C\), using \(a=1+(C-1)\rho(x)\) | \(\rho(y)/C,\ 1/C,\ (a+Cy)/(aC(1+y))\) |
| \(a\ge C\), using \(a=C+x\) | \(\rho(y)/a\) |

The first row handles \(b<1\), splitting at \(b=1/C\).
The second row handles larger \(b\).
For the lower two rows \(ab<1\) gives \(b<1/a\). If \(a<C\), the
third choice of \(b\) spans \(1/C<b<1/a\). When \(a\ge C\),
the last row already has \(bC<1\). Each \(F\) uses the same
free or capped interval as in the early region.
These give eight ordered and sixteen middle charts.

## Reversed singletons and the late interval

Now \(1<C<2,\ D<C,\ E>1+1/C\). Put \(\alpha=aC,\ \beta=bC\).
The principal bound is \(\alpha\beta<C^2\).
For \(\alpha,\beta\le1\), each has its own \(\rho\) coordinate
or the value one. A coordinate in \((1,C^2)\) is
\(1+(C^2-1)\rho(t)\). If one coordinate is at least \(C^2\),
write it as \(C^2+t\) and take the other to be a \(\rho\) fraction
of \(C^2\) divided by that coordinate.
If both exceed one, choose \(\alpha\) in \((1,C^2)\) and
\(\beta=1+(C^2/\alpha-1)\rho(t)\).
This gives the eleven choices used by the checker.
The \(F\) cap again depends on \(\beta>1\).

Write \(h=C(D+a)-1\). If \(h\le0\) then \(\alpha<1\).
Use \(D=(1-\alpha)\rho(t)/C\) or its endpoint
\(D=(1-\alpha)/C\). In both cases \(E=1+1/C+r\).
If \(h>0\), the condition \(T(C,D+a,E)>0\) gives
\[
E=1+1/C+\frac{(1+C)^2\rho(r)}{Ch}.
\]
When \(\alpha\le1\), the attainable \(h\) are
\(0<h<C^2+\alpha-1\), and \(D=(1-\alpha+h)/C\).
Choose \(h=(C^2+\alpha-1)\rho(t)\).
When \(\alpha>1\), use \(D=C\rho(t)\) and \(h=\alpha-1+CD\).
The two nonpositive \(h\) charts apply to the four choices with
\(\alpha<1\), and the positive \(h\) chart applies to all eleven.
This gives nineteen charts and includes \(h=0\).

## Exact coefficient and boundary checks

The standard-library checker reconstructs the degree-nine matching
polynomial on the six-axis slice. It verifies the stored reduced
rational maps against the formulas and expands the numerator of the
substituted matching polynomial. All coefficients in the 69 charts
are nonnegative. The variable \(w\) changes only \(F\).
The checker verifies that its only possible denominator factor is
\(1+w\). At positive parameters the cleared polynomial is therefore
at least its value at \(w=0\), yielding
\[
Q(a,b,c,d,e,f)\ \ge\ (1+w)^{-2}Q(a,b,c,d,e,0).
\]
The same inequality holds at chart boundaries by continuity on the
valid rational map. All denominators there are positive in the
analytic parametrization. At a strict budget point, the crossed
deletion leaves the five-axis strict budget, whose matching
polynomial is positive by the proper-slice certificate.
This supplies strict positivity on every stated chart, including
\(E=1+1/(C+a)\) and \(D=C\). A genuine spectral gap has \(Q=0\).
[Proper-slice positivity](HoldenChambers.md) · [Exact chart verifier](HoldenChambersMixed.py) · [Reduced maps](HoldenChambersMixed.json)

~~~sh
python -E -s -B -OO HoldenChambersMixed.py
~~~
