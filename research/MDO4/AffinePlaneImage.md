# The plane image of a finite affine parameter

Let \(K\) be an algebraically closed field, \(Q\) a prime ideal in
finitely many affine variables, and \(A=K[x]/Q\). Let
\(g:K[T]\to A\) be a finite injective \(K\)-algebra map. Choose an
affine polynomial \(T_0\) representing \(g(T)\) and any affine
polynomial \(u\). The minimal polynomial \(P(T,Y)\) of \([u]\) over
\(K[T]\) is monic in \(Y\). For every \(t,z\in K\),
\[
 P(t,z)=0\quad\Longleftrightarrow\quad
 \exists x\in V(Q),\quad T_0(x)=t,\quad u(x)=z .
\]
The equivalence includes special parameter values and multiple roots.
[Lean theorem](AffinePlaneImage.lean)

Evaluation at \([u]\) defines \(e:K[T][Y]\to A\), with \(e\) on
coefficients given by \(g\). Finiteness makes \(g\) integral, so \(e\)
is integral as well. The minimal polynomial generates \(\ker e\)
because \(K[T]\) is integrally closed and \(A\) is a domain containing
\(K[T]\). If \(P(t,z)=0\), the kernel of evaluation at \((t,z)\) is
a maximal ideal containing \(\ker e\). Lying over produces a maximal
ideal of \(A\) above it. Its pullback to \(K[x]\) is the vanishing ideal
of a point by the Nullstellensatz. The two evaluation relations give
that point's values of \(T_0\) and \(u\).

Conversely, evaluation at \(x\in V(Q)\) factors through \(A\). Applying
it to \(e(P)=0\) gives \(P(T_0(x),u(x))=0\). The Lean theorem returns
both directions and the divisibility description of \(\ker e\).
