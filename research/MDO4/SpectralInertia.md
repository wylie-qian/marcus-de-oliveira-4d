# Hessian rank from the two sides of the matching equation

Consider a smooth gap slice \(g(p,t)\) with a connected graph of simple
roots of \(Q(g(p,t))=0\) in the variable \(t\). Write
\(h=C(g)\mathbf1/(3K(g))-g\) and \(A=H(h)\), and suppose \(K\ne0\)
on the graph. In a neighborhood of every point of the graph, the
determinant identity gives
\[
\det A=-Q(g)^2/K(g)^2.
\]
Since the root is simple, the local side \(Q>0\) and the local side
\(Q<0\) consist of nonsingular matrices. Their negative indices are
locally constant as the base point moves. Indeed, the implicit function
theorem gives a product chart with \(Q\) as the transverse coordinate.
Each sufficiently small side in that chart is connected. The two
indices are therefore constant on the connected root graph.
[Determinant identity](IsoclinicGlobalClassical.md)

A reference point can be on the boundary of the graph's parameter
domain. It suffices that graph points tend to it, \(K\ne0\) there, and
some transverse direction in the ambient slice has nonzero derivative
of \(Q\). A local product chart with that direction identifies both
signs of \(Q\) at the reference with the corresponding signs on the
graph. In particular the reference may use a different transverse
coordinate from the interior graph.

At a reference, suppose \(A\) has rank twelve and a negative
nonsingular principal minor of size twelve. In the corresponding
block decomposition let \(B\) denote the size-twelve block and \(S(t)\)
its Schur complement. At the root \(S=0\). Along a transverse curve
the coefficient of \((t-t_*)^2\) in \(\det S(t)\) is positive, since the
coefficient in \(\det A\) is negative and \(\det B<0\).
It equals \(\det(S'(t_*))\). The symmetric two-dimensional form
\(S'(t_*)\) is definite, so the two side indices differ by two.

At any root, continuity of the nonzero eigenvalues implies
that the difference of the two nearby indices is at most the nullity.
Lean proves this bound for continuous symmetric matrix families. It
also transports the two indices from references in preconnected
nonsingular sets to any point in the closure of both sets. Thus the
nullity is at least two. [Lean inertia bounds](SpectralInertia.lean)

In an orthogonal splitting by the
kernel at the root, every Schur complement entry is \(O(t-t_*)\).
A nullity greater than two would give a determinant
vanishing to order at least three, whereas the squared simple root
has order exactly two. The nullity is two, and the determinant
also shows that \(H(h'(t_*))\) restricts nonsingularly to the kernel.
Indeed, this restriction is the limit of \(S(t)/(t-t_*)\) in the
orthogonal splitting. Its signature gives the local indices of \(S(t)\)
for \(t>t_*\) and the reversed signature for \(t<t_*\). A two-index
change requires definiteness. Along the transverse curve \(C(h)=0\)
identically. The matching quadrics would put the imaginary part in
the kernel and make its tangent quadratic value zero. Definiteness
forces it to vanish, contradicting \(K(h)=K(g)\ne0\).
[Checked matching and tangent equations](SpectralCubic.lean)

For a polynomial transverse curve \(g(t)\), Lean checks the rank
conclusion using the polynomial matrix \(C(g)J-3K(g)H(g)\).
Its determinant has factor \(-3^{14}K(g)^{12}Q(g)^2\). The order-
of-vanishing bound follows by bringing the matrix at zero to rank
normal form over the coefficient field. Every Leibniz term takes
one factor of the parameter from each of the columns zero at that
point. `rank_hessian_at_simple_matching_root` takes the square identity
and the two adjacent indices as hypotheses, and gives rank twelve for
the original height-normalized Hessian. [Lean rank theorem](SpectralRootOrder.lean)

The same local proof starts from endpoint indices on a single ray
whenever the ray has just one positive simple root and its height is
defined throughout. Nonsingularity between each endpoint and the
root gives the two local indices directly.

| Classes | Verification of the two sides |
| --- | --- |
| Five and six pure four-cycles | Scale all crossed coefficients. For five cycles, \(P(t v)/t^5\) decreases strictly from infinity to zero, since \(P\) has positive constant and degree at most three. The factor \(P-4E_5\) has one simple root on every positive ray, and \(K>0\). The six-cycle ratio gives the same conclusions. The simplex of ray directions is connected in each case. [Five cycles](HoldenFiveCycles.md) · [Six cycles](HoldenSixCycles.md) |
| Four mixed five-cycle classes | Use the connected small-root graphs and the additional large-root graph for the fourth class. At each \(a=0\) reference scale the crossed coefficients together. The reference derivative in \(a\) can vanish, so the local sides are matched by the sign of \(Q\). [Four mixed classes](HoldenTangent.md) |
| Two principal blocks and four crossed pairs | Scale \(c,d\) on the connected large-principal root graph. The height has \(K<0\) there. [Two principal blocks](HoldenTwoPrincipalCycles.md) |
| Two principal and one singleton, or three principal blocks, with three crossed pairs | Use the common crossed scale on the connected triangle graphs. The quadratic-height cuts give \(K>0\) on both graphs. [One singleton](HoldenTwoPrincipalTriangle.md) · [Three principals](HoldenPrincipalTriangle.md) |
| One principal and two singleton blocks with three crossed pairs | Scale \(d,f\) with \(e\) fixed on the connected projected budget graph. The quadratic-height cut excludes \(K=0\) there. [Crossed triangle](HoldenChambersTriangle.md) |
| Three singleton blocks and three crossed pairs | The exact endpoint indices are seven and five in each product region. The three-cap extrapolation provides the last unique simple ray. This uses the endpoint version above. [Singleton cycles](HoldenThreeSingletonCycles.md) |

The standard-library checker verifies rank twelve, a negative
principal minor, nonzero \(K\) and transverse simplicity at eleven
references for the ten graph classes. The singleton-cycle verifier
checks the two endpoint indices for the remaining class. For the
pure five and six classes this argument replaces the height-direction
crossing with the radial crossing. The determinant-square identity is
the input from the eight-point geometry. [Exact reference checker](SpectralInertia.py)

```sh
python -E -s -B -OO SpectralInertia.py
```
