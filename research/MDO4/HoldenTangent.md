# Simple matching roots on the mixed five-cycle slices

All four seven-maximizer classes with five positive four-cycle
coefficients and one positive principal or singleton coefficient
satisfy the support bound for every four-dimensional unitary.
The proof excludes their gaps for complex rank-at-most-two scores.
[Gap coordinates](SevenContacts.md) · [Exact checker](HoldenTangent.py)

## A tangent to the cubic rules out a real score

Write \(k=K(g)/2\), \(P=C(g)/6\), and \(q=Q(g)/4\) for the
quadratic, cubic, and matching polynomials of a normalized gap.
On a smooth curve \(g(s)\) with \(k\ne0\), put
\(h(s)=(P/k)\mathbf1-g(s)\). Its cubic vanishes identically, and
\[
\det H(h(s))=-Q(g(s))^2/K(g(s))^2.
\]
At a simple root of \(Q(g(s))\), the determinant has order exactly two
with a negative quadratic coefficient. The algebraic secant
rank bound gives \(\operatorname{rank}H(h)\le12\). A rank of at most
eleven would force the determinant to vanish to order at least
three under this smooth perturbation, by multilinearity in a
basis starting with the kernel. The rank is therefore twelve.
[Matching polynomial](IsoclinicGlobalClassical.md) · [Secant rank argument](HoldenFiveCycles.md)

Let \(N\) be the real kernel and \(d=h'(s)\) at the root.
The quadratic coefficient is the product of the twelve nonzero
eigenvalues of \(H(h)\) times \(\det(H(d)|_N)\).
If the first product is negative, the determinant of the real symmetric
two-dimensional restriction is positive, so the restriction is definite.
For the imaginary part \(y\) of a complex matching score with real part
\(h\), the matching quadrics imply \(y\in N\) and
\(H(y)y=H(h)h\). Contracting the latter identity with the tangent gives
\[
y^TH(d)y=h^TH(d)h=\tfrac13(C\circ h)'(s)=0.
\]
Definiteness forces \(y=0\), contrary to \(K(y)=K(h)=K(g)\ne0\).
This argument uses the tangent direction to the cubic. [Matching quadrics](SpectralMatching.lean)

The sign of the product of the twelve nonzero eigenvalues is
constant on each connected set of these rank-twelve candidates.
At a reference point any nonzero principal twelve-by-twelve
minor has this sign, by an orthogonal eigendecomposition and
the square of the selected eigenvector determinant. A rank-twelve
limit point can therefore serve as the reference for a connected branch.

## The four restrictions

Use \(a\) for the principal or singleton coefficient and \(b,c,d,e,f\)
for the five four-cycle coefficients, in the order shown.

| Case | Axis of \(a\) | Axes of \(b,c,d,e,f\) |
| --- | --- | --- |
| 1 | \(1423\) | \(3142,2413,4312,3421,2341\) |
| 2 | \(1423\) | \(3142,2413,4312,3421,4123\) |
| 3 | \(2143\) | \(3142,2413,4312,2341,4123\) |
| 4 | \(2143\) | \(3142,2413,4312,3421,2341\) |

The exact checker verifies that these supports and their images
under the 24 symmetries exhaust all choices of one principal
or singleton axis and five four-cycle axes. In each case set
\(P_0=P|_{a=0}\), \(E=bcdef\), and \(R_0=P_0-4E\).
The checker interpolates \(k,P,q\) in the six ordinary coordinates.
It verifies \(q|_{a=0}=P_0R_0\) with \(P_0>0\)
and total degree at most three. [Exact checker](HoldenTangent.py)

In case 1 the positive-degree coefficients of \(q\) as a cubic in
\(a\) are positive polynomials in \((b,c,d,e,f)\).
In cases 2 and 3, \(P>0\) and
\[
q/P=(1+a)R_0+aT+a^2V
\]
with \(T\) having nonnegative coefficients and \(V>0\).
The functions \(q\) in case 1 and \(q/(P(1+a))\) in cases 2 and 3
increase strictly with \(a\ge0\) and tend to infinity.
Each has a unique positive simple root exactly when \(R_0<0\).
In case 4 write \(q=q_0+a q_1+a^2q_2\).
The checker verifies \(q_1>0\) and \(q(1)>0\).
There is a unique simple root in \(0<a<1\) precisely when \(R_0<0\),
and a unique simple root in \(a>1\) precisely when \(q_2<0\).

The region \(R_0<0\) is path connected because \(P_0/E\)
is a sum of reciprocal monomials. Two points in the region
can be joined by increasing each to their componentwise maximum.
The simple roots are continuous over this region.
For the large root of case 4, the positive monomials of \(q_2\)
have combined degree one or two in \(d,e\) and its negative
monomials have combined degree three or four. At fixed \(b,c,f\)
and fixed positive ratio \(d:e\), the function \(q_2/(de)\)
decreases strictly from positive infinity to negative infinity
as \(d,e\) scale together. The region \(q_2<0\) is therefore the
connected region above a continuous threshold in the common scale.
This proves connectedness of the large-root branch.

In cases 1 and 2 the quadratic \(k\) is positive by its coefficients.
In case 3, \(k=k_0-ad\) with \(k_0=k|_{a=0}>d\).
Substituting \(a=k_0/d\) into \(q/P\) and clearing \(d^2\) gives
a polynomial with positive coefficients. The threshold \(k=0\)
therefore lies beyond the unique root. In case 4,
\(k=k_0-a(d+e)\) with \(k_0>d+e\).
Substituting \(a=k_0/(d+e)\) into \(q\) and clearing \((d+e)^2\)
likewise gives a positive polynomial. Thus the small root has
positive \(k\) and the large root has negative \(k\).

For all four connected branches over \(R_0<0\), use the limit
reference \(a=0\) with each four-cycle coefficient two except
\(f=5/3\) in cases 1, 2 and 4, and \(d=5/3\) in case 3.
The checker verifies \(q=0\), \(k\ne0\), and the negative principal
minor. Scaling the five coefficients slightly upwards gives
\(R_0<0\), since \(P_0/E\) decreases strictly on a positive
ray. The \(a\)-root tends to zero by the strict increase in cases
1 to 3 and the simple root at zero in case 4. For the large root of case 4 use
\((a,b,c,d,e,f)=(176/7,1,1,3,3,1)\), with the same exact checks.
All the checked minors delete zero-based matching indices 11 and 13.
Thus the eigenvalue-product sign is negative on every branch,
and the tangent criterion excludes every gap in these classes.

~~~sh
python -E -s -B -OO HoldenTangent.py
~~~
