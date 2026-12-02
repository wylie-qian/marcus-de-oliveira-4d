# Three principal blocks and three crossed pairs

The seven-contact class with positive axes \(2143,3412,4321,3142,4312,4123\)
satisfies the support inequality for every unitary. Write \(a,b,c,d,e,f>0\)
for the coefficients, with \(a,b,c\) principal. Assume a strict failure
budget. The first three coefficients lie in the projected region from the
principal product bounds. A cyclic relabeling preserves the whole slice
and acts transitively on its principal axes. [Principal projection](HoldenPrincipalProjection.md) · [Exact checker](HoldenPrincipalTriangle.py)

## The gap can meet the matching equation on at most one radial branch

Use \(q=Q/4\), \(k=K/2\), \(P=C/6\), where \(C\) is the invariant cubic.
Fix a positive direction for the three crossed pairs. On replacing
\((d,e,f)\) by \(t(d,e,f)\), write \(q=\sum_{j=0}^5 q_j t^j\).
Exact expansion on each principal chamber gives \(q_0>0\) and
\(q_1,\ldots,q_4\ge0\). The leading coefficient is
\[
 q_5=def(de+df+ef)\,(a^2+b^2+c^2-2ab-2ac-2bc).
\]
The bracket is
\((\sqrt a-\sqrt b-\sqrt c)(\sqrt a+\sqrt b+\sqrt c)
(\sqrt a+\sqrt b-\sqrt c)(\sqrt a-\sqrt b+\sqrt c)\).
It is negative exactly when the three positive square roots are the
sides of a nondegenerate triangle. The function \(q(t)/t^5\) decreases
strictly from positive infinity to \(q_5\), with negative derivative.
There is one positive simple root precisely in that triangle region.

The triangle region in the square roots is convex. The principal cost
region is preserved by scaling all three coefficients towards zero.
To connect two permissible triples, first shrink each into a cube with
all square roots below \(1/2\), connect them linearly there, and reverse
the second shrinking. The small cube lies in the principal cost region.
The positive crossed directions, normalized to sum one, form a connected
open simplex. The root varies continuously over this connected base,
so its graph is connected. [Polynomial and simplex coefficients](HoldenPrincipalTriangle.py)

## The real height is defined on the entire graph

The two lower invariants are
\[
\begin{aligned}
 k &= 1+ab+ac+bc+(1-c)d+(1-a)e+(1-b)f+de+df+ef,\\
 P &= 1+abc+d+e+f+de+df+ef .
\end{aligned}
\]
If all principal coefficients are at most one, \(k>0\).
Otherwise use cyclic symmetry to place an exceeding coefficient at \(a\).
Then \(a(b+c)<1\), so \(b,c<1\). All terms in \(k\) outside
\(e(1-a+d+f)\) are positive or zero. Thus \(k\le0\) would require
\(d+f<a-1\). On this region use
\[
 a=1+s,\qquad (b,c)=\frac{(v,w)}{a(1+v+w)},\qquad
 (d,f)=\frac{s(i,j)}{1+i+j}.
\]
These substitutions cover the prescribed strict inequalities. After
clearing the positive denominators, the polynomial \(q\) has
nonnegative integer coefficients and positive constant. Therefore
\(k>0\) everywhere on the root graph.

At \(a=b=c=1/2,\ d=e=f=12\), the root has \(P/k=27/26\).
The Hessian of \(h=(P/k)\mathbf1-g\) has a principal twelve-by-twelve
minor of determinant \(-863638391808/169\), obtained by omitting
zero-based indices 1 and 2. The simple-root argument gives rank twelve
on the entire graph. The product of its twelve nonzero eigenvalues
therefore stays negative. The tangent of \(h\) restricts to a definite
form on the Hessian kernel, excluding the imaginary part of a true
rank-at-most-two matching score. This uses the cubic-tangent argument
only after establishing that the height exists on every point of the
connected graph. [Tangent and matching quadrics](HoldenTangent.md) · [Reference determinant and coefficient checks](HoldenPrincipalTriangle.py)
