# Two principal axes and four four-cycles

The seven-maximizer class with positive axes
\(2143,3412,4312,3421,2341,4123\) satisfies the support bound for
every four-dimensional unitary. The proof uses the principal
product bound to select a coefficient region. Within that
region the cubic-tangent criterion excludes every candidate
score. [Principal bound](PrincipalBudget.lean) · [Cubic tangent](HoldenTangent.md)

Let \(a,b,c,d,e,f\) be the ordinary coefficients in the listed
axis order and use \(q=Q(g)/4\), \(k=K(g)/2\).
Strict failure forces \(ab<1\). A reference-preserving
relabeling exchanges \(a,b\) and the two pairs \((c,d),(e,f)\),
so assume \(a\ge b\). [Exact checker](HoldenTwoPrincipalCycles.py)

## The coefficient region

For \(a<1\) and \(b<1\), substitute \(a=A/(1+A)\),
\(b=B/(1+B)\) with \(A,B>0\). Clearing the denominators gives
positive coefficients, so \(q>0\). On \(1\le a<1+e+f\), substitute
\[
b=\frac{u}{a},\qquad
u=\frac{B}{1+B},\qquad
a=1+(e+f)\frac{A}{1+A}.
\]
The resulting polynomial after clearing denominators has positive
coefficients and is positive also at \(A=0\).
The checker separately verifies positivity at \(a=1+e+f\).
Every candidate therefore has \(a>1+e+f\).

Write \(a=1+e+f+\alpha\), \(b=B/(a(1+B))\),
\(c=zt\), and \(d=t\) in the remaining region. All five parameters
\(\alpha,B,e,f,z\) and the scale \(t\) are positive.
In the polynomial \(a^2(1+B)^2q\), the coefficients of
\(t^0,t^1,t^2\) are positive and the coefficient of \(t^4\)
is negative. Dividing the polynomial by \(t^3\) gives a strictly
decreasing function of \(t\), with limits positive and negative
infinity. Each parameter choice gives exactly one positive simple
root. The positive parameter orthant is connected and the root
varies continuously, so the whole candidate set is connected.

The exact quadratic restriction is
\[
k=(1+e+f-a)(c+d)+1+e+f+ab-b(e+f).
\]
It decreases with \(t\) and crosses zero at \(t=N/D>0\), where
\[
N=a(1+B)(1+e+f)+B(1+\alpha),\qquad
D=a(1+B)\alpha(1+z).
\]
Substitution of this scale into \(a^2(1+B)^2q\) and multiplication
by \(D^4\) leaves only positive coefficients. The matching root
is therefore beyond this scale and has \(k<0\).
[Exact substitutions](HoldenTwoPrincipalCycles.py)

## The cubic tangent

At the reference point
\((a,b,c,d,e,f)=(4,1/8,10,10,1,1)\) the checker verifies \(q=0\),
\(k\ne0\), and a negative principal twelve-by-twelve minor of
\(H((C(g)/(3K(g)))\mathbf1-g)\), deleting matching coordinates
0 and 1. At any simple matching root on this branch the rank
is twelve by the cubic-tangent argument. The sign of the product
of the twelve nonzero eigenvalues stays negative throughout the
connected branch. The tangent in the common crossing scale
then has definite Hessian on the kernel. Its contraction with
the matching quadrics forces a genuine imaginary part to be zero,
contradicting \(K(g)\ne0\). [Matching quadrics and rank](HoldenTangent.md)

~~~sh
python -E -s -B -OO HoldenTwoPrincipalCycles.py
~~~
