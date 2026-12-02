# Integer certificates with one interpolated coordinate

A degree-six section in six variables can be checked at seven integer vectors whose five largest-variable positions use the five-variable encoding. For any seven distinct integers \(t_j\), use

\[
 (t_j,b,b^7,b^{49},b^{343},b^{2401}),\qquad b=2^{216}.
\]

For the difference of the two proposed polynomials, first leave the first variable free and specialize its other five variables at this fixed tuple. The resulting univariate integer polynomial has degree at most six. Its seven zero values make every coefficient zero. Each coefficient is itself the value of a five-variable polynomial at the Kronecker point. Its coefficient and individual degree bounds are inherited directly from the original difference. The signed Kronecker test therefore makes each five-variable polynomial identically zero. [General interpolation and Kronecker theorem](KroneckerSlices.lean)

This procedure uses the same coefficient bound as the one-point proof. The entry \(b^{16807}\) drops out of all the determinant inputs. The matching-specific theorem accepts the actual integral gap and an explicit sparse factor as inputs and concludes the identity over the entire integral polynomial ring. [SectionSquareSlices.lean](SectionSquareSlices.lean) · [Bounds for the signed difference](SectionSquareCertificate.lean)
