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
The imaginary part of a complex matching score with real part \(h\)
would instead satisfy \(K(y)=K(h)=K(g)>0\).

Lean checks the identities and the contradiction in
`kernel_quadratic_nonpos` and `no_matching_lift`. The theorem
`no_rank_two_of_scaled_gap` accepts the original twenty-four products
of a complex matrix of rank at most two and any positive exceptional
scale. [Lean proof](SpectralFiveCycles.lean)
