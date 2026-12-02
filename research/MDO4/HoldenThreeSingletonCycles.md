# Three singleton axes and three four-cycles

The seven-maximizer class with positive coefficients \(a,b,c,d,e,f\)
at \(1423,3241,4132,2413,4312,2341\) satisfies the support bound
for every four-dimensional unitary. In the strict unitary budget,
any matching root is the unique positive simple root on the ray
scaling the three crossed coefficients, with
\[
\chi=a^2+b^2+c^2-2ab-2ac-2bc<0.
\]
The change of Hessian inertia along this ray excludes a genuine
complex rank-at-most-two score.
[Exact checker](HoldenThreeSingletonCycles.py) · [Gap coordinates](SevenContacts.md)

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

## The CCF budget and radial extrapolation

The symmetries of the support permute the three singleton
coefficients and move the opposite crossed axes with them.
The two-singleton and one-crossed-pair bound gives
\[
e<\frac{(1+a)(1+b)}{ab-1}
\]
when \(ab>1\), and gives the corresponding bounds for \(f\)
when \(ac>1\) and \(d\) when \(bc>1\).
For a crossed coefficient with upper bound \(L\), use
\(L U/(1+U)\) with \(U>0\).
[Three-axis bound](HoldenTriples.md)

The following singleton parameters cover all cases with at least one
such cap. The parameters \(A,B,C\) are positive, apart from \(A=0\)
when allowed in the last row.

| Exceeded products | Order | Singleton parameters |
| --- | --- | --- |
| \(ab\) only | \(a\ge b\) | \(a=1+A,\quad b=(1+a^2B)/(a(1+B)),\quad c=C/(a(1+C))\) |
| \(ab,ac\) only | \(a\) common to the two products | \(a=1+A,\quad b=(1+a^2B)/(a(1+B)),\quad c=(b+aC)/(ab(1+C))\) |
| \(ab,ac,bc\) | \(a\ge b\ge c\) | \(b=1+B,\quad a=b+A,\quad c=(1+b^2C)/(b(1+C))\) |

For a given triple \((d,e,f)\), write \(q(t)=\sum_{j=0}^5 q_jt^j\)
along \((td,te,tf)\) with the singleton coefficients fixed.
Define
\[
W_k=\sum_{j=0}^4\left(\binom5k-\binom jk\right)q_j,\qquad 1\le k\le5.
\]
The checker clears positive denominators under each parametrization
and finds nonnegative coefficients for all five \(W_k\).
A positive term survives at every limiting boundary where \(B\)
or \(C\) tends to infinity or \(A=0\). Thus \(W_k>0\)
throughout the corresponding strict cap region.
[Exact extrapolation certificate](HoldenThreeSingletonCycles.py)

At a candidate \(q(1)=0\), the inequality \(W_5=q(1)-q_5>0\)
forces \(\chi<0\). For \(0<t\le1\), scaling the crossed
coefficients down preserves the caps. Applied at that scaled point,
the inequality \(W_1>0\) reads \(5q(t)-tq'(t)>0\).
Thus \(q(t)/t^5\) is strictly decreasing up to \(t=1\),
and the root there is simple. For \(\lambda>1\), use the
binomial identity
\[
\lambda^5q(1)-q(\lambda)=\sum_{k=1}^5(\lambda-1)^k W_k>0 .
\]
This excludes every larger root, including beyond the caps.
The simple-root inertia argument now applies in all three cap
regions and completes the support proof.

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
