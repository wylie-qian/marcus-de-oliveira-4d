# Affine contact fibers and covering branches

`ContactContinuation.exists_minimal_prime_lt_point` gives a minimal prime
strictly below the evaluation ideal of a point in a fiber defined by fewer
polynomials than variables. Specializing the variables one at a time gives
a chain of prime kernels of length equal to the number of variables.
Krull's height theorem bounds the height of the minimal prime by the
number of equations. The Nullstellensatz then gives another rational point
on the same component. [Lean proof](ContactContinuation.lean)

`exists_curve_prime_lt_point` chooses a prime below the evaluation ideal
with no intermediate prime up to that ideal. In the quotient, the point
has height one. Noether normalization and going down bound the number
of independent parameters by one, and integral incomparability bounds
the quotient's dimension by the dimension of its normalization ring.
The resulting curve passes through the prescribed point and has a finite
injective polynomial parameter. [Lean proof](ContactContinuation.lean)

`exists_polynomial_image_compl_of_nonconstant` gives a nonzero polynomial
whose roots contain every missing value of a nonconstant coordinate on a
prime affine component over an algebraically closed field. The generic
prime of the affine line belongs to the image on prime spectra. Chevalley's
theorem provides a constructible image, and a constructible piece containing
the generic prime contains a principal open. Extending a prime above each
closed point of this open to a maximal ideal and applying the
Nullstellensatz produces the required rational preimage.
`exists_cofinite_coordinate_on_fiber` combines this with the height bound
for a list of coordinates that separates the base point. [Lean proof](ContactContinuation.lean)

For the contact argument, retain one old contact as the reference and fix
the other \(|S|-1\) complex differences. If \(|S|\leq5\), also fix the
complex excess. The total number of equations is at most five in six
variables. The complete matching differences separate the initial point
when the nodes are distinct and the functional is nonzero.
[Parameter recovery](ContactFiber.lean)

For a monic polynomial \(P(t,Z)\), `exists_cover_of_separable` starts from
separability over \(\mathbb C(t)\). Clearing denominators in the Bézout
identity for \(P\) and \(P_Z\) gives a nonzero polynomial \(g(t)\). Every root
is simple where \(g\ne0\). The root projection there is a finite covering.
The complex implicit function theorem supplies local root graphs, and
Cauchy's root bound gives properness of the projection. Path lifting over
the punctured right half-plane reaches every parameter from any given
sheet. Over an open convex subset with simple roots, the lift gives a
single-valued holomorphic root branch through any chosen point of its fiber.
[Lean proof](ContactContinuation.lean)

For any nonconstant parameter \(t\) on the affine curve, every nonzero
element of the coordinate ring divides some nonzero polynomial in \(t\).
If this failed, a prime containing the element could avoid all nonzero
parameter polynomials. The prime would be maximal by the dimension
bound, and its rational point would supply a linear parameter polynomial
in the prime. Localizing in \(t\) thus gives the entire function field,
which is finite over \(\mathbb C(t)\).

`exists_primitive_presentation_of_curve` scales a primitive element into
the coordinate ring and makes it integral over \(\mathbb C[t]\). Its
minimal polynomial \(P(t,Z)\) is monic and separable over the rational
function field. The kernel of evaluation at the primitive element is
exactly \((P)\). The original generators are polynomials in that
element after multiplication by their parameter denominators.

`exists_plane_model_of_curve` makes the resulting point maps explicit.
Away from the roots of one nonzero polynomial \(d(t)\), it identifies the
affine curve with the roots of \(P(t,Z)\). A point maps to the value of
its parameter and its primitive coordinate. The inverse maps \((t,z)\)
to \(x_i=N_i(t,z)/d(t)\). The proof compares the principal localizations
of the two rings and lifts point evaluation along their isomorphism.
The positivity and analytic branch arguments can use these rational
coordinate maps on the covering domain.
[Lean proof](ContactContinuation.lean)
[Finite-fiber argument](ContactFiberSeven.md)
