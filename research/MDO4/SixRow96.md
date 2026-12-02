# The section with three singleton blocks and three crossed blocks

Section 96 uses the ordinary axes `(3,4,5,8,9,11)`. Its signed section
polynomial along a ray that scales the three crossed coefficients is
\(p(t)=\sum_{j=0}^5 q_jt^j\). The strict unitary budget gives the three
two-singleton caps for the crossed coordinates. Five rational charts
cover the generic ordered singleton triples. The coefficient checks
give \(W_k\ge c\) in those charts, where \(c\) is the smallest singleton
coefficient and \(W_k=\sum_{j<5}(\binom5k-\binom jk)q_j\). The estimate
extends by continuity after perturbing the three singleton coordinates
by distinct positive slopes. Its right-hand side stays strictly
positive on the full six-axis support.
[Mathematical certificate](HoldenThreeSingletonCycles.md) · [Chart cover](SixRow96ChartGeometry.lean) · [Unitary caps and boundary argument](SixRow96Scalar.lean)

At a candidate \(p(1)=0\), the first extrapolator gives \(p'(1)=-W_1<0\).
The binomial expansion with \(t>1\) gives \(p(t)<0\). At \(0<t<1\),
apply the same expansion to the scaled point with extrapolation factor
\(1/t\). Scaling preserves the three caps, so this gives \(p(t)>0\).
The last extrapolator gives \(q_5<0\), which requires the square roots
of the singleton coordinates to satisfy the strict triangle inequalities.
[Radial identities](SixRow96Radial.lean)

In that triangle cone, the continuous choice
\[
T=14+\frac{\sum_{j=0}^4|q_j|}{-q_5}
\]
lies in the negative tail. The coefficient bound follows from
\(T^j\le T^4\) for \(j\le4\). The cone of triangle sides and positive
crossed directions is convex. At scale \(T\), the Hessian is nonsingular
throughout the cone and has index five by the rational reference ray.
At scale zero, it has index seven throughout the nonnegative orthant.
The simple root at one consequently has rank twelve and index five.
At that rank the second characteristic coefficient is the product of
the negatives of the twelve nonzero eigenvalues, so it is negative.
This gives the principal minor required by the cubic tangent exclusion.
[Tail comparison](SixRow96Tail.lean) · [Reference congruence](SixRow96Seed.lean) · [Principal-minor sign](SixRow96InertiaParity.lean)

The Lean checker reuses the five packed radial coefficient evaluations
in each chart. The two largest charts have degree two in the final
chart parameter. Evaluations at zero, one, and two recover twice each
of its three coefficients before the packed sign test. The fixed
degree bounds keep the other parameters independent, and the positive
denominators carry the checked signs back to the original coordinates.
[Packed checks](SixRow96Checks.lean) · [Unitary budget theorem](SixRow96.lean)

The two generated Lean data files can be rebuilt with the Python standard
library. The chart generator also expands and checks all 25 lower bounds.

```sh
python -E -s -B -OO SixRow96ChartsData.py SixRow96ChartsData.lean
python -E -s -B -OO SixRow96SeedData.py SixRow96SeedData.lean
```
