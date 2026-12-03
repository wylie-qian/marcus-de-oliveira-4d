# The small row 4 surface with three fixed coefficients

Fix \((a,b,d)=(1/6,1/4,128)\) in the stored axis order \((0,1,2,3,7,8)\). For every \(e,f>0\), each root of the row 4 section with \(0<c<1\) has positive score quadratic and a negative definite constant quadratic on its Hessian kernel. This excludes a complex rank-at-most-two matching at every such root. For \(e\ge3\) there is exactly one such root for every \(f>0\). The previously isolated root at \(e=8,f=1/8\) lies on this surface. [Exact polynomial checker](PrincipalDFFImaginarySurface.py) · [Standard-library certificate for the curve at e=8](PrincipalDFFImaginaryCurve.md)

## Positive roots

Write \(t=f/(1+f)\). Removing the strictly positive factor \(1+f\) from the stored section gives a polynomial proportional to \(fD(c,e)-N(c,e)\), with \(N,D\) quadratic in each variable. Equivalently the root satisfies \(P=-N+t(N+D)=0\).

For \(0<e\le59/20\), \(P>0\) on the open unit square in \(c,t\). For \(e\ge3\) one has \(P(0,e,t)>0>P(1,e,t)\). A quadratic with those endpoint signs has exactly one root in \((0,1)\). This root depends continuously on \((e,t)\). Indeed, every subsequential limit of roots is a root in \([0,1]\), and the two strict endpoint signs and uniqueness determine it. On \(59/20\le e\le3\), the signs \(P_c<0\) and \(P_e(1,e,t)<0\) let each small root continue at its fixed \(t\) to \(e=3\). The entire small-root graph is therefore path connected. The checker verifies these signs after clearing positive denominators on each interval. It also proves \((N+D)/c^2>0\) there, so both \(N,D\) are positive at each root.

## Constant signature

Multiply the gap by \(12D\) and call the resulting vector \(g\). Let \(J=H(\mathbf1)\), \(k=g^{\mathsf T}Jg\) and \(T=g^{\mathsf T}H(g)g\). The checker divides the entries of \(T\mathbf1-3kg\) by their common polynomial factor. The resulting height vector is \(h\). It computes two polynomial kernel columns by fraction-free elimination, omitting the zero-based coordinates 1 and 8 from the principal pivot. It verifies all fourteen Hessian equations for both columns.

The quadratic height, the common height factor, the twelve-dimensional pivot determinant, and the two-dimensional Gram determinant of \(J\) have eight distinct polynomial factors altogether. For each factor \(F\), a nonzero resultant \(\operatorname{Res}_c(P,F)\) excludes a common zero. The checker factors the resultants exactly and certifies their signs for \(e\ge59/20\) by clearing positive denominators. One linear factor \(L=A(e)c-B(e)\) uses this test for \(e\ge3\). In the intervening strip \(A,B>0\) and \(D_c<0\). Polynomial division gives

\[
 A^2D(B/A,e)=-11734305625(e+129)^2(A-B).
\]

If \(L\ge0\), then \(B/A\le c<1\), so \(D(c,e)\le D(B/A,e)<0\). This contradicts the positive denominator on the graph.

At the rational point \(e=8,c=241/1000\), the checker computes the corresponding \(t\in(0,1)\) exactly. There \(k>0\), the first Gram entry is negative, and its determinant is positive. The proven nonvanishing and connectedness transport those signs to every small root. The height normalization gives \(h^{\mathsf T}Jh>0\). Any complex matching lift would give an imaginary part in \(\ker H(h)\) with the same positive quadratic value. [Matching quadrics](SpectralCubic.lean) · [Lean fixed-form implication](CommonImaginaryQuadrics.lean) · [Two-column kernel criterion](SimpleRootKernelPlane.lean)

The surface identities, root ranges and resultants use exact integer polynomial arithmetic in python-flint 0.9.0. The Lean files establish the general kernel and matching implications. From the repository root run

```sh
python -B -OO research/MDO4/PrincipalDFFImaginarySurface.py
```
