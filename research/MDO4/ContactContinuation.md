# Affine contact fibers and covering branches

`ContactContinuation.exists_minimal_prime_lt_point` gives a minimal prime
strictly below the evaluation ideal of a point in a fiber defined by fewer
polynomials than variables. Specializing the variables one at a time gives
a chain of prime kernels of length equal to the number of variables.
Krull's height theorem bounds the height of the minimal prime by the
number of equations. The Nullstellensatz then gives another rational point
on the same component. [Lean proof](ContactContinuation.lean)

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

To apply the polynomial covering to an affine curve with nonconstant
excess \(t\), take a primitive element of its function field over
\(\mathbb C(t)\). After scaling the primitive element, its monic equation
has polynomial coefficients. Localize the base away from a common
denominator so the primitive element lies in the localized coordinate
ring and the original generators are polynomials in that element. Division
by the monic equation then identifies the localized ring with the
localized hypersurface ring. Its geometric points are related by rational
coordinate maps. The remaining steps for the curve application are this
coordinate-ring identification and the approximation of the initial point
by points above the retained parameters.
[Finite-fiber argument](ContactFiberSeven.md)
