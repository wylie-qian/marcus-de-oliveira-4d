# Approximation at the initial affine curve point

Let \(Q\) be a prime ideal cutting out a one-dimensional complex affine
curve, and let \(f\notin Q\). Every point of \(V(Q)\), including a
singular point, lies in the Euclidean closure of the points where
\(f\ne0\). The theorem is `good_points_dense_curve`. [Lean proof](AffineCurveDensity.lean)

1. The curve-selection theorem supplies a finite injective parameter \(t\).
   `good_points_dense_curve_of_parameter` uses it directly in the contact-growth proof.
   For an independently given curve, `good_points_dense_curve` obtains such a parameter by Noether normalization. Each
   coordinate is integral over \(\mathbb C[t]\), so it satisfies a
   monic polynomial. The root projections of these polynomials are
   proper. Their compact preimages bound all affine coordinates above
   a compact set of parameters. This makes \(t\) proper and its fibers
   finite. [Properness and finite fibers](RootDensity.lean)
2. For a specified point \(p\), the linear form \(u(x)=\sum_i a^i x_i\)
   separates it from all other points of the fiber for all but finitely
   many complex \(a\). The plane image \((t,u)\) is the full root locus
   of the monic minimal polynomial of \(u\) over \(\mathbb C[t]\),
   including the exceptional fibers. [Separation](RootDensity.lean) · [Plane image](AffinePlaneImage.lean)
3. At a root \((t_0,u_0)\), the polynomial evaluated at \(u_0\) tends to
   zero as \(t\to t_0\). If all roots of a nearby monic polynomial of
   degree \(d\) were at distance at least \(\varepsilon\) from \(u_0\),
   that evaluation would have modulus at least \(\varepsilon^d\).
   Thus each neighborhood contains roots above any dense set of
   parameters. Properness makes the image of a closed affine set under
   \((t,u)\) closed. The separated fiber then lifts this closure
   statement to the specified \(p\). [Root and affine approximation](RootDensity.lean)
4. In the curve coordinate ring, \(f\) divides a nonzero polynomial
   \(b(t)\). Taking the good parameters to be the complement of the
   finite set of roots of \(b\) gives the claimed density.
   [Parameter multiple](ContactContinuation.lean) · [Composition](AffineCurveDensity.lean)
