# The five crossed axes and two compatible singleton axes

The matching quadrics exclude every normalized gap of the form
\[
g=e_++aF_{3142}+bF_{2413}+cF_{4312}+dF_{3421}+eF_{2341}
   +f_1B_{3241}+f_2B_{2314}
\]
with nonnegative ordinary coefficients. The proof covers the pure
five-four-cycle class and the mixed class in case 2 of the table in
the tangent proof. Conjugation by \((12)(34)\) exchanges \(1423\) and
\(3241\), \(3142\) and \(2413\), and \(2341\) and \(4123\), while
fixing the exceptional ray and the two other four-cycle axes.
[Matching coordinates](BlockGapCoordinates.lean) · [Mixed classes](HoldenTangent.md)

For the original unitary budget, every support contained in the seven
directions and every image of such a support under one of the 24
physical symmetries passes. This includes subsets on the boundary
where some coefficients vanish. The proof uses the singular
matching equations for the actual rank-two matrix on each of these
subsets. [Budget theorem](BudgetFiveCycles.lean) · [Unitary symmetry](BudgetSymmetry.lean)

Write \(h=M\mathbf1-g\), \(J=H(\mathbf1)\), \(C(x)=x^TH(x)x\),
and \(K(x)=x^TJx\). The quadratic \(K(g)\) has the positive pure
five-cycle formula. Adding the two singleton coefficients adds
\[
f_1(1+a+d+e+ad+ae+de)+f_2(1+b+c+e+bc+be+ce)+f_1f_2(1+e)
\]
to \(C(g)/6\), so \(C(g)>0\). Consequently any matching score has
\(M=C(g)/(3K(g))>0\). [Pure five-cycle invariants](HoldenFiveCycles.md)

For the zero-based matching basis let
\(v=(1+e)(e_0+e_{12})-e(e_7+e_8)\), where \(e_i\) are coordinate
vectors. The exact identity \(H(g)v=0\) holds for all coefficients in
this slice. For \(y\in\ker H(h)\), put
\((x,k_1,z,k_3)=((Jy)_0,(Jy)_2,(Jy)_3,(Jy)_6)\), \(A=a+b\), and
\(B=c+d\). The two rows obtained by pairing \(H(h)y\) with
\(\mathbf1\) and \(v\) give
\[
(A-B)x+(1+A)k_1+(2+A+B+e)z-Ak_3=0,
\qquad e(k_1+z)+(1+e)k_3=0 .
\]
Set \(U=1+e\), \(L=U(1+A)+Ae\), \(T=B-A\), \(S=1+B+e\),
and \(W=k_1+z\). These equations give \(LW=U(Tx-Sz)\).
In the four coordinates of \(Jy\) the quadratic equals
\(-2x^2-2xk_1+2xk_3+2k_1z+2k_1k_3+2z^2\).
After elimination, \(L^2K(y)=p x^2+q xz+r z^2\), where
\[
\begin{aligned}
p&=-2L^2-2(U+e)LT-2eUT^2,\\
q&=2L^2+2(U+e)L(S+T)+4eUTS,\\
r&=-2(U+e)LS-2eUS^2 .
\end{aligned}
\]
Here \(r<0\), and the discriminant identity is
\[
4pr-q^2=16eUL^2(AB+Ae+A+Be+B+e+1)\ge0.
\]
Completing the square gives \(K(y)\le0\), including \(e=0\).
The matching quadrics give \(K(y)=K(h)=K(g)>0\) for the imaginary part
of any complex matching score with real part \(h\), a contradiction.

Lean checks the identities and the contradiction in
`kernel_quadratic_nonpos` and `no_matching_lift`. The theorem
`no_rank_two_of_scaled_gap` accepts the original twenty-four products
of a complex matrix of rank at most two and any positive exceptional
scale. [Lean proof](SpectralFiveCycles.lean)

## The principal and five crossed axes

For case 3 of the tangent table, let \(a,b,c,d,e,f\) be the coefficients
at \(2143,3142,2413,4312,2341,4123\). With \(A=b+c\), \(B=e+f\),
write \(K(g)=2N\), where
\[
N=(1+A)(1+d+B)+dB-ad .
\]
The direct argument applies for \(d>0\) and \(N>0\). The quadratic
height cut in the tangent proof gives this sign throughout that
case's matching-root graph. [Case 3 height cut](HoldenTangent.md)

The row vector
\[
v=-(a+d+1)(e_0+e_1+e_6)-(a+1)e_5+d e_7
\]
again satisfies \(H(g)v=0\). Its quadratic value is \(2d(a+d+1)>0\),
and \(g^T Jv=0\). Since \(J\) has positive index two, the joint
\(J\)-orthogonal complement of \(g,v\) has nonpositive \(K\).
The same two row pairings put every vector in \(\ker H(h)\) in that
complement. The four pivot coordinates of \(J\) give a nonsingular
principal block of determinant one, and the displayed four-coordinate
form takes both signs. Thus its positive and negative indices are both two.
[Height rank](SpectralHeight.lean)

The Lean calculation uses elimination in the four coordinates of \(Jy\).
For \(L=a+d+1\) and \(S=1+d+B\), the restricted quadratic
\(L^2 S K(y)\) has discriminant \(4pr-q^2=16dL^3 N\) and leading
coefficient \(p=2d[(1+B)(A-a)-N]=2d[d(a-A)-(1+B)L]<0\).
The cubic of \(g\) is positive for the nonnegative coefficients, so
the matching quadrics require a nonzero height. The theorem
`no_rank_two_of_mixed_scaled_gap` excludes the real rank-two gaps
on this slice under the stated positive quadratic condition.
[Lean proof](SpectralFiveCycles.lean)

## Two negative-height references

At the case 4 large-root reference \((176/7,1,1,3,3,1)\), the height
quadratic on the Hessian kernel in free coordinates \((11,13)\) is
\(\operatorname{diag}(0,-1639758140055/214939795456)\), with
\(K(g)=-1692/7\). At the two-principal and four-crossed reference
\((4,1/8,10,10,1,1)\), the corresponding form in free coordinates
\((10,13)\) is \(\operatorname{diag}(0,-180758563/17740888)\), with
\(K(g)=-67/2\). Both exact forms admit real kernel vectors satisfying
\(K(y)=K(g)\). The tangent proof uses a further quadratic form at these
points. [Exact reference checker](SpectralInertia.py)

The remaining eight classes each have an algebraic matching root
with nonsingular gap Hessian \(H(g)\). The checker uses four rational
references and five affine rays, one for each of the other branches.
On a ray, the cleared matrix \(C(g)J-3K(g)H(g)\) has entries of degree
at most three. Evaluations at the integers from zero through 42
therefore verify its stated determinant identity. The bracketed root
factor changes sign, and polynomial greatest common divisors show
that no positive root of this factor is a zero of \(K(g)\) or of
\(\det H(g)\). This gives a specific failure of the extra gap-kernel
row used above as a method for the remaining classes.
[Exact checker](SpectralRowObstruction.py)
