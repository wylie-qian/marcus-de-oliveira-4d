# Integer evaluations of the three-axis matching eliminant

For ordinary axes \(I\) and integer coefficients \(v\), `gap` forms
\(g=e+\sum_a v_a T_{I_a}\) in the fourteen matching coordinates.
`point` gives the integer input \(v_a=b^{(d+1)^a}\) used by the
Kronecker certificate. The evaluator checks the determinant of
\(H(C(g)\mathbf1-3K(g)g)\) by integer fraction-free elimination.
At \(K(g)\ne0\), a determinant value
\(-3^{14}K(g)^{12}(4q)^2\) determines the value \(E(g)=-432q^2\)
by the cleared-height determinant identity. [Integer evaluator](ExactDeterminant.lean) · [Cleared-height identity](SpectralTangent.lean)

The first residual three-axis representative is \((0,1,2)\). Its
normalized section root from the exact polynomial determinant is
\[
q=(1+x)(1+y)(1+z)(1-xy-xz-yz+2xyz).
\]
The matching invariants on this section are \(K(g)=2(1+xy+xz+yz)\)
and \(C(g)=6(1+xyz)\). They allow the kernel check to use the small
polynomial expressions for both scalars. The encoded point is
\((x,y,z)=(b,b^7,b^{49})\) with \(b=2^{216}\). The source represents
the inputs by these powers and the root by integer arithmetic.
[Exact polynomial sections](EliminantSections.md) · [Residual representatives](FiniteBudgetTarget.md)

The sixteen residual triples share the same base and weights. For each
triple, `evaluate_residual_encoding` checks the nonzero quadratic and
the cleared determinant using its root value from `TripleSectionData`.
`eliminant_residual_encoding` gives \(E=-432q^2\) at the resulting
integer point. Recovery of the polynomial uses this equality with the
separate degree and coefficient bounds. [Shared coefficient table](TripleSectionData.lean) · [Kronecker recovery](KroneckerCertificate.lean)

On the pinned Lean 4.33.1 toolchain, compiling the module with all sixteen
checks took 84.40 seconds. The Lean process used a peak working set of
4,437.7 MiB, including imports and kernel verification. An independent
exact recomputation found a maximum absolute determinant bit length of
194,441 among these inputs.

[Lean certificates](TripleKroneckerValue.lean)
