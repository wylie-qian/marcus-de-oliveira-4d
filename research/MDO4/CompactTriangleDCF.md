# Compact checks for the two-principal triangle

For row 38, write the six positive coefficients as \(a,b,c,f,d,g\), with \(a\ge b\).
Let \(u=1-ab>0\). The two projected DCF inequalities are
\(a<u/c+u/d\) and \(b<u/c+u/g\).

Use \(p=\sqrt{ab}\), \(R=a/p=1+s\), and \(y=p/(1-p)\). Then
\(a=pR\), \(b=p/R\), \(p=y/(1+y)\), and \(u=(1+2y)/(1+y)^2\).
Put \(t=ac/u\), \(D=ad/u\), \(G=bg/u\). The two cost inequalities become
\[
D(t-1)<t,\qquad G(t-R^2)<t .
\]

The three charts use the following coordinates. A capped variable \(X\)
with \(Xr<t\), \(X,r>0\), is represented by
\(X=tX'/[r(1+X')]\), where \(X'=Xr/(t-Xr)>0\).

| Range | \(v\) | \(d\) coordinate | \(g\) coordinate |
| --- | --- | --- | --- |
| \(0<t\le1\) | \(1/t-1\) | \(d\) | \(g\) |
| \(1<t\le R^2\) | \((R^2-t)/(t-1)\) | cap \(D\) with \(r=t-1\) | \(G\) |
| \(R^2<t\) | \(t-R^2\) | cap \(D\) with \(r=t-1\) | cap \(G\) with \(r=t-R^2\) |

The middle chart has \(s>0\), so its denominator factor
\(R^2-1=s(s+2)\) is positive. The upper chart has \(v>0\).
The lower and middle charts include \(v=0\), and the lower and upper
charts include \(s=0\). [Chart coverage](CompactTriangleDCFCharts.lean)

Write \(q=q_5+q_{<5}\), where the subscript is total degree in \(f,d,g\).
In each chart the coefficient of each of \(1,f,f^2\) in \(q_{<5}\) is
cleared with a positive product. The kernel checks the resulting
coefficients after subtracting fourteen squares of monomial differences
with nonnegative monomial factors. The positive anchor in the constant
coefficient is \(1\) in the lower chart and the product of the squared
crossed parameters in the other two charts.

Consequently \(q_{<5}>0\). At \(q=0\), the leading term
\(fdg(fd+fg+dg)[(a+b-c)^2-4ab]\) is negative, giving the strict triangle
condition used in the spectral exclusion. [Coefficient check](CompactTriangleDCFSigns.lean)

## Radial coefficients on the triangle

The existing triangle parametrization is
\(c=p[s^2/R+4v/(1+v)]\), with \(v>0\). After clearing denominators
the radial coefficients of degrees zero through three have
nonnegative coefficients, with constant coefficient one at degree zero.
The numerator at degree four has nonnegative coefficients after subtracting
\[
y^4v^2f^2\left[
vR(s+2)^2(d-Rg)^2+
(20+60s+55s^2+10s^3)(d-g)^2
\right].
\]
The leading radial coefficient is negative throughout the triangle.
This gives the same unique simple positive radial root, using a
single triangle chart. [Radial checks](CompactTriangleRadial.lean)

## Height denominator at every ordered root

If \(f<a-1\), write \(t=sy-1>0\) and \(F=f/(a-1-f)>0\).
Then \(p=(1+t)/(1+s+t)\) and \(f=stF/[(1+s+t)(1+F)]\).
Leave \(d,g\) unchanged and use the same \(c\) formula.
The cleared full polynomial minus its positive anchor \(d\) and the square
\[
s^3t^8F^2d^2g^2(8+3s)(v-1)^2
\]
has nonnegative coefficients. Every root therefore has \(f\ge a-1\).
Because \(b<1\), the height quadratic
\[
K=2[1+ab+(1-b)g+fg+f+d(1-a+f+g)]
\]
is strictly positive. [Height check](CompactTriangleHeight.lean)
