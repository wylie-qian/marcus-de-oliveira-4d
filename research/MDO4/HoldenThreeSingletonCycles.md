# A radial exclusion for three singleton axes and three four-cycles

Consider the seven-maximizer class with positive contact coefficients
\(a,b,c,d,e,f\) at \(1423,3241,4132,2413,4312,2341\), respectively.
No complex rank-at-most-two gap in this class satisfies
\(ab,ac,bc\le1\). More generally, fix \(a,b,c\) and vary the
three crossed coefficients on a positive ray. Its unique positive
simple matching root is excluded whenever
\[
\chi=a^2+b^2+c^2-2ab-2ac-2bc<0.
\]
[Exact checker](HoldenThreeSingletonCycles.py)

A strict violation in this class also requires more than one of
\(ab,ac,bc\) to exceed one.

Let the ray be \((d,e,f)=t(v_1,v_2,v_3)\) with all \(v_i>0\).
The exact interpolation identities give \(k=K(g)/2=1+d+e+f+de+df+ef\),
which stays positive. The polynomial \(q=Q(g)/4\) has degree at most
five in \(t\). The coefficient of \(t^5\) is
\[
v_1v_2v_3(v_1v_2+v_1v_3+v_2v_3)\chi.
\]
For \(ab,ac,bc\le1\), each coefficient of \(t^0,\ldots,t^4\)
is positive. When \(a,b,c\le1\), substitute \(a=A/(1+A)\) and
likewise for the other two singleton coefficients. Otherwise a
symmetry of the slice lets us take \(a>1\). Use
\[
a=1+A,\qquad b=\frac{B}{a(1+B)},\qquad c=\frac{C}{a(1+C)}.
\]
After clearing the denominators in either case, each radial
coefficient has nonnegative ordinary coefficients. It has a
positive term of maximal degree simultaneously in the parameters
that can tend to infinity at a boundary. This gives strict
positivity when any singleton coefficient equals one in the
first substitution, or \(ab=1\) or \(ac=1\) in the second.
[Exact coefficient checks](HoldenThreeSingletonCycles.py)

In this product region there is no positive root for \(\chi\ge0\).
For \(\chi<0\), dividing \(q(t)\) by \(t^4\) gives a strictly
decreasing function from positive to negative infinity. Thus there
is one positive simple root.

## Inertia at the ends of the ray

Set \(h=(C(g)/(3K(g)))\mathbf1-g\). At \(t=0\), the exact constant term
of \(q(t)\) is positive for all nonnegative \(a,b,c\).
This restriction is \(((1+a)(1+b)(1+c))^3\).
Consequently \(H(h)\) is nonsingular at \(t=0\) on that whole region.
Its negative index is seven, by the reference \(a=b=c=0\).
[Matching determinant](IsoclinicGlobalClassical.md)

For \(\chi<0\), the negative index for all sufficiently large \(t\)
is five. The \(\chi<0\) region is connected since it is equivalent
to the strict triangle inequalities on \(\sqrt a,\sqrt b,\sqrt c\).
Include the connected positive direction parameters \(v_1,v_2,v_3\).
The leading coefficient of \(q(t)\) is negative and bounded away
from zero locally in those parameters. The lower coefficients are
locally bounded, so the nonsingular region for large \(t\) can be
chosen locally uniformly. The eventual negative index is therefore
constant on the whole connected region.
At \(a=b=c=1/2\), \(v_1=v_2=v_3=1\), the sample \(t=14\) has
\(q<0\) and follows the unique positive root by the product-region argument.
Rational symmetric elimination gives negative index five there.
[Exact reference checks](HoldenThreeSingletonCycles.py)

## Excluding a unique simple root

At a simple positive root \(t_*\) the cubic-tangent argument
gives a two-dimensional kernel \(N=\ker H(h(t_*))\) and
a nondegenerate symmetric restriction \(H(h'(t_*))|_N\).
In the splitting by \(N\) and its orthogonal complement, the
Schur complement on \(N\) is
\((t-t_*)H(h'(t_*))|_N+O((t-t_*)^2)\).
Thus crossing this root changes the negative index by two for
a definite restriction and by zero for an indefinite one.
If \(\chi<0\) and this is the only positive root, the negative
indices at the two ends are seven and five. The restriction
must be definite. Contracting the matching quadrics with
\(h'(t_*)\) then excludes a genuine score.
[Cubic tangent and matching quadrics](HoldenTangent.md)

## One singleton product greater than one

By the verified symmetries, take \(ab>1\), \(ac,bc\le1\), and \(a\ge b\).
The two-singleton and one-crossed-pair bound for \(a,b,e\)
gives \(e<(1+a)(1+b)/(ab-1)\) under the strict budget.
Cover this region by
\[
a=1+A,\quad b=\frac{1+a^2B}{a(1+B)},\quad
c=\frac{C}{a(1+C)},\quad e=\frac{(1+a)(1+aB)E}{aAB(1+E)} .
\]
Here \(A,B,C,E>0\), with \(B\) or \(C\) tending to infinity
at \(b=a\) or \(ac=1\). The cap on \(e\) is the last quotient
with the factor \(E/(1+E)\) omitted.
[Three-axis bound](HoldenTriples.md) · [Exact projection](HoldenThreeSingletonCycles.py)

Keep \(e\) fixed and instead vary only \(d=v_1t\), \(f=v_3t\).
The polynomial in \(t\) has degree at most four. In the projected
region its coefficients of degrees zero, one and two are positive.
Its degree-four coefficient is \(v_1^2v_3^2 L\), where
\[
L=A_0+e\chi,\qquad
A_0=(1+a)(1+b)(1+c^2)+c(1-a^2-b^2)>0 .
\]
The positivity of \(A_0\) uses \(c(a^2+b^2)\le a+b\).
Each coefficient of the monomials \(d^2f,df^2\) exceeds
\((1+e)L\) throughout the projection. The checker verifies these
claims by coefficient signs after clearing denominators, including
the two limiting boundaries. Thus there are no positive roots when
\(L\ge0\). When \(L<0\), division by \(t^3\) gives a strictly
decreasing function from positive to negative infinity. There is a
unique positive simple root and necessarily \(\chi<0\).

At \(t=0\), vary \(e\) down to zero within the projection.
The constant radial term stays positive, including at \(e=0\).
The negative index is therefore seven. At large \(t\), consider the
larger connected parameter domain
\[
\chi<0,\qquad e>\max(0,A_0/(-\chi)),\qquad v_1,v_3>0.
\]
Its connectedness follows from the strict triangle coordinates
and the continuous lower bound on \(e\). Its leading radial term
is negative, so the eventual index is locally constant as before.
At the reference \(a=b=c=1/2\), \(e=14\), \(v_1=v_3=1\)
the first three coefficients are positive and the fourth-degree
coefficient is negative. The checked point \(t=14\) is beyond
the unique positive root and has negative index five.
The index change from seven to five across the unique simple
root excludes the corresponding spectral gap.

An unresolved candidate in this support must have at least two of
\(ab,ac,bc\) greater than one. It must also have either \(\chi\ge0\),
more than one positive root on its three-crossing ray, or a nonsimple
positive root.

## A genuine gap outside the strict budget

The coefficients
\[
(a,b,c,d,e,f)=(1,3,3,41/5,1,1)
\]
give a genuine rank-two score with maximum \(369/143\) at
\(2143,2314,3142,3412,3421,4123,4321\).
Its gap is exactly the indicated nonnegative combination of the
six block indicators and the normalized exceptional ray.
The crossing ray through this point has a second matching root
at scale \(160/87\).
[Exact matrix reconstruction](HoldenThreeSingletonWitness.py)

The real Hessian kernel has two free coordinates \((s,t)\).
The matching quadrics for the imaginary part give
\[
s^2=\alpha+\beta t^2,\qquad st=\gamma+\delta t^2
\]
with rational constants determined by row reduction.
Putting \(W=t^2\) gives
\((\beta-\delta^2)W^2+(\alpha-2\gamma\delta)W-\gamma^2=0\).
The leading coefficient is positive and the constant is negative.
The positive root gives a real imaginary-part vector by
\(t=\sqrt W,\ s=(\gamma+\delta W)/\sqrt W\).
The nonsquare rational discriminant makes \(W\) quadratic.
The nonreal number \(r=i\sqrt W\) generates a quartic field
containing \(W=-r^2\). The checker uses its rational power basis.

To recover the matrix, normalize its first row and column to ones.
For \(i,j>1\), choose a permutation with \(1\mapsto1,\ i\mapsto j\).
Divide its complex product by the product after exchanging the
images of rows \(1,i\). This determines the normalized entry
\((i,j)\). The checker verifies every division, all two-by-two
minors of the three-by-three residual after subtracting the all-ones
matrix, and all 24 products after rescaling the first row by the
identity product ratio.

The unitary bound on \(3241,4132,2413\) is the two-singleton and
one-crossed-pair bound. The witness has
\[
(1+b)(1+c)+d(1-bc)=-248/5,\qquad
\frac{1}{1+b}+\frac{1}{1+c}+\frac1d=\frac{51}{82}<1 .
\]
If \(y,z,F\) are the three associated mass roots, Cauchy–Schwarz gives
\(by^2+cz^2+dF^2\ge(y+z+F)^2-y^2-z^2\ge2\tau\).
The witness is therefore outside every strict failure budget.
Its existence requires a budget condition in a proof covering this
whole class. [Two-singleton and one-crossed-pair bound](HoldenTriples.md)

~~~sh
python -E -s -B -OO HoldenThreeSingletonCycles.py
python -E -s -B -OO HoldenThreeSingletonWitness.py
~~~
