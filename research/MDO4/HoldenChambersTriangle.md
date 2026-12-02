# A principal block, two singletons and a crossed-pair triangle

The seven-contact class with positive ordinary axes
\((0,3,4,7,9,12)\) satisfies the support inequality for every
four-dimensional unitary. The contact labels in this order are
\(2143,1423,3241,3142,4312,4123\). Write \(a,b,c,d,e,f>0\) for the
ordinary coefficients. A strict failure budget gives
\[
\begin{aligned}
J &= b+c+e-a(b+c)e>0,\\
T_b &= (1+b)(1+c+a)+e(1-b(c+a))>0,\\
T_c &= (1+c)(1+b+a)+e(1-c(b+a))>0.
\end{aligned}
\]
The two DCF bounds share the central crossed coefficient \(e\), giving
\(J\) after the singleton merge. The shifted CCF bounds give \(T_b,T_c\).
These three constraints depend only on \(a,b,c,e\). They define a
convenient enlarged budget for the spectral calculation.
[Budget polynomials and symmetries](HoldenChambers.md)

## The matching roots are radial and simple

Write \(q=Q/4\) for the degree-nine matching polynomial and
\(q=\sum_{i,j=0}^2 q_{ij}(a,b,c,e)d^if^j\) on the selected slice.
Simultaneously exchanging \(b,c\) and \(d,f\) preserves the slice.
The coefficient of \(d^2f^2\) is
\[
L=G+eH,\quad G=1+a+b+c+ab+ac+bc,\quad
H=a^2+b^2+c^2-2ab-2ac-2bc .
\]
Under \(J,T_b,T_c>0\), the constant term \(q_{00}\) is positive and the
coefficients with \(1\le i+j\le2\) are nonnegative. Here
\(q_{00}/((1+b)(1+c))\) equals the four-axis factor from the shifted
CCF proof. That factor is positive for \(b\ge c\) by the displayed
decomposition in that proof, and the exchange handles \(c\ge b\).
The unshifted CCF polynomial is positive as well, since it is affine
in the coefficient decreased from \(c+a\) to \(c\) and positive at
zero. The same argument gives both unmerged DCF polynomials from \(J\).
[Four-axis factor](HoldenFourAxes.md)

The checker gives nonnegative coefficient remainders for \(q_{01}\)
and \(q_{11}\) after subtracting positive multiples of these budget
polynomials, the four-axis factor and squared differences.
It certifies \(q_{02}\) by the complementary substitutions
\(e=t/(1+t)\) and \(e=1+t\) for \(t\ge0\). The exchange covers
\(q_{10}\) and \(q_{20}\). For the higher coefficient, the checker gives
\[
q_{12}\ \ge\ b T_b+\tfrac14 e(a-2c)^2+(1+b+e)L
\]
coefficientwise after subtraction. The exchange covers \(q_{21}\).
Thus \(L\ge0\) gives \(Q>0\). [Exact coefficient checks](HoldenChambersTriangle.py)

Fix a positive direction \(D,F\) and set \(d=tD,\ f=tF\).
When \(L<0\), the function \(q(tD,tF)/t^3\) decreases strictly from
positive infinity to negative infinity. Its nonconstant terms are the
three nonnegative lower coefficients divided by positive powers of
\(t\) and the negative linear term \(LD^2F^2t\). The constant term
of \(q\) is strictly positive. Thus there is a unique positive
simple root and it varies continuously with the base and direction.

## The root graph is connected

The base consists of \(a,b,c,e>0\) with \(J,T_b,T_c>0\) and \(L<0\).
Let \(S=b+c,\ s=a+b+c,\ m=ab+ac+bc\), and \(\lambda=-H>0\).
Hold the ratios of \(a,b,c\) fixed and shrink all three by a factor
\(1/u\), where \(u\ge1\). At the new triple the lower endpoint
for \(e\) is
\[
e_*(u)=(u^2+su+m)/\lambda .
\]
For each fixed triple the three budget constraints are affine in \(e\)
and positive at \(e=0\). Whenever they hold above \(e_*(u)\), they
also hold at the endpoint.

Put \(Y=u^2+su+m\). At \(e_*(u)\), the merged DCF constraint is
equivalent to
\[
a S-u^2 < \lambda S u/Y .
\]
Where the left side is positive, \(u^2<aS<m\), so \(u/Y\) is
increasing. Where the left side is nonpositive, the inequality
holds directly. If \(B=b(a+c)\), the shifted CCF constraint
for \(T_b\) reduces to
\[
B-u^2 < \lambda (u^2+su+B)/Y .
\]
The right side increases because \(m-B=ac>0\). The other shifted
constraint follows by the same calculation with \(b,c\) exchanged.
The endpoint therefore keeps every strict budget constraint
during shrinking. On any finite shrinking interval, continuity
allows a common positive margin above \(e_*(u)\).
An initial vertical segment reaches that margin within the allowed
interval of \(e\).

Shrink into the region where all three square roots are below \(1/2\).
There \(aS,b(a+c),c(a+b)<1\), so the three constraints hold for
all \(e>0\). The condition \(H<0\) means that
\(\sqrt a,\sqrt b,\sqrt c\) are the sides of a nondegenerate triangle.
Their triangle inequalities and the three upper bounds describe a
convex region in the square roots. Connect two shrunken triples in
that region, keeping \(e\) above its continuous lower endpoint.
This proves path connectedness of the base. The positive directions
with \(D+F=1\) also form a connected interval. The unique simple
radial roots give a connected graph over these parameters.

## The Hessian signature excludes the whole graph

The quadratic invariant is
\[
k=K/2=(1+d)(1+f)+e(1+d+f-a).
\]
At \(k=0\), one has \(a>1+1/e\), while \(J>0\) gives
\(a<1/(b+c)+1/e\). Consequently \(b+c<1\).
Substitute \(a=(1+d+f)+(1+d)(1+f)/e\) into \(q\) and clear \(e^2\).
Then set \(b=x/(1+x)\), \(c=y/(1+y)\) and clear positive
denominators. The checker finds nonnegative coefficients and a
positive coefficient on \(e\). This is strictly positive since
\(e>0\) and it excludes \(k=0\) at a root.

At the rational point \((1/2,1/2,1/2,8,361,8)\) on the graph,
\(k=12075/2\) and the height is \(361/350\).
The principal twelve-by-twelve Hessian minor deleting zero-based
indices \(11,13\) equals \(-1510178671045645029/76562500\).
The simple-root tangent argument gives Hessian rank twelve
throughout the graph. The product of its nonzero eigenvalues
keeps its negative sign by connectedness. The tangent restricts
to a definite form on the two-dimensional kernel, excluding the
imaginary part required by the matching quadrics of a complex
rank-at-most-two score. This eliminates every spectral gap on
the graph and completes the support proof.
[Simple-root tangent argument](HoldenTangent.md) · [Exact checker](HoldenChambersTriangle.py)

~~~sh
python -E -s -B -OO HoldenChambersTriangle.py
~~~
