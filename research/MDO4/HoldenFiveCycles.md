# Five four-cycle axes cannot support a spectral gap

A gap whose exceptional coefficient is positive and whose ordinary block
coefficients are supported on five four-cycles cannot arise from the
real parts of complex rank-at-most-two matching products. This excludes
the class with five positive four-cycle coefficients and eight maximizers for every
four-dimensional unitary. The argument uses the sign of a quadratic
form on the real Hessian kernel. [Exact checker](HoldenFiveCycles.py)

The six four-cycle axes are equivalent under the simultaneous
relabelings fixing Holden's exceptional function \(e_+\).
It suffices to omit \(4123\). Normalize the exceptional coefficient
to one and let \(a,b,c,d,e\ge0\) be the ordinary coefficients of
\(3142,2413,4312,3421,2341\), respectively. Write \(g\) for this
gap array in matching coordinates. [Gap coordinates](SevenContacts.md)

## The connected set of algebraic candidates

Use the skew cubic \(C(x)=x^TH(x)x\), the constant Hessian
\(J=H(\mathbf1)\), and \(K(x)=x^TJx\). The checker verifies
\[
\begin{aligned}
K(g)&=2(1+a+b+c+d+e+ac+ad+ae+bc+bd+be+ce+de),\\
C(g)&=6P,\\
Q(g)&=4P(P-4abcde),
\end{aligned}
\]
where \(P=P_0+eP_1\) and
\[
\begin{aligned}
P_0&=1+a+b+c+d+ab+ac+ad+bc+bd+cd+abc+abd+acd+bcd,\\
P_1&=1+a+b+c+d+ab+ac+bd+cd.
\end{aligned}
\]
The matching polynomial \(Q\) and its reference square-root branch
are those of the classical matrix proof. [Matching polynomial](IsoclinicGlobalClassical.md)

Here \(K(g)>0\) and \(P>0\). A spectral gap would have \(Q(g)=0\), which
forces all five coefficients to be positive and
\[
\Delta=4abcd-P_1>0,\qquad e=P_0/\Delta .
\]
This parameter domain in \((a,b,c,d)\) is path connected. The ratio
\(P_1/(abcd)\) is a sum of reciprocal monomials and is nonincreasing
in each coordinate. The domain is its sublevel set below four in
the strictly positive orthant. Any two points can be joined by paths
increasing the coordinates to their componentwise maximum.
The formula for \(e\) is continuous on this domain.

Let \(M=C(g)/(3K(g))\) and \(h=M\mathbf1-g\). The shift identity for
the cubic gives \(C(h)=0\). Also \(Q(g)=0\) gives \(\det H(h)=0\).
This \(h\) would be the real score vector, since the real spectral
scores satisfy \(C(h)=0\). [Spectral constraints](SpectralMatching.lean)

## Nondegeneracy on the whole domain

The Hessian along the height pencil has determinant
\[
\det H(m\mathbf1-g)=F_0+F_1m+F_2m^2+F_3m^3 .
\]
Indeed \(J\) has rank four, so the degree in \(m\) is at most four.
Its degree-four coefficient is proportional to the determinant of
\(H(g)\) compressed to \(\ker J\). That compression kills \(\mathbf1\),
since \(\mathbf1\in\ker J\) and \(H(g)\mathbf1=Jg\). Thus the degree is
at most three.

Interpolation in the five ordinary coefficients gives \(F_2,F_3\),
whose total degrees are at most twelve and eleven. The checker
evaluates determinants at \(m=0,1,-1,2\) on the 6,188-point grid of
total degree at most twelve. It verifies that \(3K F_2+2C F_3\) is
divisible by \(P-4abcde\). Thus on the candidate domain
\(F_2=-2M F_3\).

For the cubic height coefficient the checker verifies \(F_3=-2KR\).
It also checks the following identity after substituting \(e=P_0/\Delta\)
and clearing \(e\)'s denominator:
\[
\Delta^2 R =
(4abcd+abc+abd+acd+ad+bcd+bc)P_0 S,
\]
where
\[
S=4abcd(ac+ad+a+bc+bd+b+c+d+\tfrac32)
   -ac(1+a)(1+c)-bd(1+b)(1+d).
\]
In the domain \(4abcd>P_1\), the polynomial \(P_1\) dominates both
\((1+a)(1+c)\) and \((1+b)(1+d)\). It follows that \(S>0\),
so \(F_3<0\). As \(M>0\), the coefficient of \(t^2\) in
\(\det H(h+t\mathbf1)\) is
\[
F_2+3M F_3=M F_3\ne0
\]
everywhere in the domain.

The projective secant variety of the eight-point space has dimension
eleven. The projective gradient map of the skew cubic sends it to a
nine-dimensional variety. The Hessian determinant vanishes on the
cubic precisely along that secant variety. These facts apply to the
entire algebraic candidate domain via \(C(h)=\det H(h)=0\), since
\(K(h)=K(g)>0\) ensures \(h\ne0\).
[Theorem 3.4, Corollaries 3.9 and 3.12, Proposition 3.19](https://doi.org/10.1112/plms/pds016)

On the affine cone over the secant variety take a generic smooth
point whose gradient is a smooth nonzero point of the image cone.
The differential of the gradient sends the 12-dimensional tangent
space into the 10-dimensional tangent space of the image cone.
The ambient space has two more directions. Thus the differential,
which is a nonzero scalar multiple of \(H(h)\), has rank at most
twelve. Its thirteen-by-thirteen minors vanish on a dense open
subset of the irreducible secant cone and hence everywhere on it,
including the singular points.

At each real candidate \(h\), use an orthogonal basis starting with its
Hessian kernel. The coefficient of \(t^2\) in the perturbed determinant
would vanish if the kernel had dimension at least three. Thus
\(\operatorname{rank}H(h)=12\). In a basis adapted to this
two-dimensional kernel the coefficient of \(t^2\) is
\[
\det\!\big(H(h)|_{\ker(H(h))^\perp}\big)
\det\!\big(J|_{\ker(H(h))}\big).
\]
Its nonzero value proves that the restriction of \(K\) to the kernel
is nondegenerate throughout the domain.

## Excluding the real spectral scores

The local kernel bases can be chosen continuously by solving the
linear equations using a nonzero twelve-by-twelve minor. The inertia
of the nondegenerate restriction of \(K\) is therefore constant on the
connected parameter domain. At \(a=b=c=d=2,\ e=5/3\), row reduction
gives the matrix of the restriction in the two free-coordinate vectors
as
\[
\begin{pmatrix}-9/2 & -9/4\\ -9/4 & -9/4\end{pmatrix},
\]
which is negative definite. Consequently \(K\) is negative definite
on every kernel in the domain.

For a complex matching score \(h+iy\), the matching quadrics give
\(H(h)y=0\) and \(H(y)y=H(h)h\). Contracting the latter equality with
\(\mathbf1\) and using symmetry of the cubic polar form gives
\[
K(y)=K(h)=K(g)>0 .
\]
This contradicts negative definiteness on the kernel of \(H(h)\).
Thus the pure five-four-cycle gap never occurs. The four-cycle
symmetry gives the same conclusion for each omitted axis. For the
original H2 chart Lean proves the kernel condition and equality of
the real and imaginary quadratic values for every member of the
Hessian pencil in `imaginary_score_kernel_quadrics`. [SpectralMatching.lean](SpectralMatching.lean)

The spectral exclusion persists near each of these real candidates.
Otherwise choose a sequence of nearby spectral real scores and
normalize each imaginary part to norm one. A subsequential limit would
belong to the real Hessian kernel at the candidate and have
nonnegative \(K\), by the same quadratic equation.

```sh
python -E -s -B -OO HoldenFiveCycles.py
```
