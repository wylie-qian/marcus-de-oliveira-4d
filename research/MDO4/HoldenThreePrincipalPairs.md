# The three principal blocks with crossed pair axes 7, 8 and 9

Write \(a,b,c,d,e,f\) for the positive coefficients on
\((0,1,2,7,8,9)\). The matching polynomial is positive throughout the
strict unitary cost region on this six-axis slice. If the third
principal coefficient \(c\) is at most one, the principal projection
covers the point by a small chamber, a large chamber for \(a,b\),
or the \(c=1\) boundary. Their transformed matching polynomials have
nonnegative coefficients. The coordinate \(f\) is free. Setting
\(f=0\) preserves the strict budget, and the resulting five-axis
matching polynomial is positive. This gives strict positivity in
these chambers. [Five-axis mixed factor](HoldenPrincipalProjection.md)

For \(c=1+s>1\) put \(u=1-c(a+b)>0\). The projected budget with
\(d'=d/u,\ e'=e/u\) and principal coefficient \(c\) is still strict.
Axes 7 and 8 satisfy the crossed-pair bound for principal 2, so
\[
 (1+d')(1+e')+c(1-d'e')=1+c+d'+e'-sd'e'>0 .
\]
Here \(a=x/[c(1+x+y)]\), \(b=y/[c(1+x+y)]\) and
\(u=1/(1+x+y)\). There are three ranges for the first crossed
coefficient.

| Range | Parametrization |
| --- | --- |
| \(sd'<1\) | \(d'=z/[s(1+z)]\) and \(e'=v\) |
| \(sd'=1\) | \(d'=1/s\) and \(e'=v\) |
| \(sd'>1\) | \(d'=(1+z)/s\) and \(e'=(c^2+z)v/[sz(1+v)]\) |

The last expression parametrizes \(0<e'<(1+c+d')/(sd'-1)\).
In each range substitute \(d=ud'\), \(e=ue'\) and clear the
positive denominators. This gives a polynomial \(L\) in the new
parameters and \(f\). In the first two ranges its coefficients
are nonnegative. In the last range every coefficient of
\(L-(1+f)L|_{f=0}\) is nonnegative. The parametrizations and their
denominators are independent of \(f\), so the positive five-axis
deletion gives \(L>0\) in all three ranges. The verifier uses the
entire interpolated integer matching polynomial and checks the
compatible minor labels. [Exact checker](HoldenThreePrincipalPairs.py) · [Projection and crossed-pair inequalities in Lean](PrincipalBudget.lean)
