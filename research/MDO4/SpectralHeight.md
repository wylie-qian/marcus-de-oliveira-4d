# Degree of the matching Hessian in the height

For a gap vector \(g\) in the fourteen matching coordinates, let
\(J=H(\mathbf1)\) and consider the polynomial matrix
\(P(X)=XJ-H(g)\). Lean proves that \(J\) has rank four over every
field and that \(\det P\) has degree at most three over every
commutative ring. Evaluating it at \(m\) gives
\(\det H(m\mathbf1-g)\). [Lean proofs](SpectralHeight.lean)

The columns of a fixed integral basis matrix \(E\) start with the
coordinate vectors indexed by \(0,2,3,6\) in zero-based coordinates.
The last ten are killed by \(J\), and the last column is \(\mathbf1\).
The checker verifies an integral inverse of \(E\) and a principal
minor of \(J\) of size four with determinant one. These facts give the
rank after casting to any field.

In the conjugated pencil \(E^TP(X)E\), only the first four columns
can involve \(X\). The last row is constant and is zero in the last
ten columns, since \(H(g)\mathbf1=Jg\) and its pairing with every
column in \(\ker J\) vanishes. Every nonzero Leibniz term therefore uses
one of the first four columns for the constant last row, leaving at
most three linear factors. Multiplication by the constant inverse
matrices transfers the degree bound to the original determinant.
[Polarization identities](SpectralCubic.lean)

The degree bound justifies recovery of the height coefficients by
four evaluations over \(\mathbb Q\). It also bounds the pole along
\(K(g)=0\) after substituting the height \(C(g)/(3K(g))\). The
square identity on the cubic is a further input in constructing
the degree-nine matching polynomial. [Matching polynomial](IsoclinicGlobalClassical.md)
