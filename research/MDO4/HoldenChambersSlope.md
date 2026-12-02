# An affine slope certificate on six axes

For axes \((0,3,5,7,10,11)\), write the ordinary coefficients
as \(a,b,c,d,e,f\), respectively. The exact checker gives a positive
factor \(P\) such that the remaining factor is affine in \(d\).
Its value at \(d=0\) is positive by the five-axis theorem. The
coefficient of \(d\) is \(D\). With \(s=a+b\), write
\[
D=(c-s)^2ef+B,\qquad
B=(1+a)(1+b)(1+c)^2+eE_a+fE_b,
\]
where \(E_a=(1+c)(1+b+as)+a-ac^2\) and \(E_b\) exchanges \(a,b\).
The checked identity uses the exact interpolation polynomial for
the given slice. [Checker](HoldenChambersSlope.py)

The strict budget makes \(J=c+e-ace\) and
\(T=(1+b)(1+c)+f(1-bc)\) nonnegative. They are the DCF and CCF
cost polynomials on the indicated axes. The checker verifies that
each displayed expression has a nonnegative coefficient
remainder after subtracting it from \(B\).

| Region | Expression subtracted from \(B\) |
| --- | --- |
| \(c\le1\) | \((ae+bf)(1-c^2)\) |
| \(a\ge1\) | \(cJ+cT+c^2(a-1)\) |
| \(e\le1\) | \(cT+ac^2(1-e)\) |
| \(f\le1\) | \(cJ+bc^2(1-f)\) |

Every subtracted expression is nonnegative on its region.
[Cost bounds](HoldenChambers.md)

In the remaining region \(a\le1\), \(c\ge1\), and \(e,f\ge1\).
If \(c\le b\), then
\[
E_b=(1+c)(1+a)+bs+b+bc(s-c)\ge0.
\]
The checker verifies that subtracting \(cJ+fE_b\) from \(B\)
leaves nonnegative coefficients. This covers \(c\le b\).

Suppose \(c>b\), so \(c+1-s\ge0\) and \(2c\ge s\).
Use \(ef\ge e+f-1\) in the square term. The resulting lower
bound for \(D\) has coefficient of \(e\) equal to
\[
(1-a)c(c+1-s)+s^2+as+s+1\ge0,
\]
and the coefficient of \(f\) exchanges \(a,b\). The new constant is
\(X=(1+a)(1+b)(1+c)^2-(c-s)^2\ge bc(1+c)\).
If \(b\le1\), these coefficients are already nonnegative.
For \(b>1\), set
\[
\lambda=\frac{(b-1)(c+1-s)}{bc-1}\ge0 .
\]
Subtract \(\lambda cT\) from the new lower bound for \(D\).
Its contribution in \(f\) exactly cancels the possible negative
term \((1-b)c(c+1-s)f\). The constant stays nonnegative since
\(\lambda(1+b)\le b\). After multiplication by \(bc-1>0\), this
last inequality has slack \(c-b+(b^2-1)(s-1)\ge0\).
All terms in the lower bound are therefore nonnegative.
This proves \(D\ge0\) throughout the strict budget. The positive
value at \(d=0\) gives positivity of the matching polynomial.
[Deleted five-axis slice](HoldenChambers.md)
