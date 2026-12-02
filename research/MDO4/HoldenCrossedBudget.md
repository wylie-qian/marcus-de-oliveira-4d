# A single diagonal mass with two crossed pair masses

Use the plus-sign exceptional ray and let \(y,F,H\) be the nonnegative
roots of \(B_{11},C_{13,14},C_{14,12}\). The claim for every unitary is
\[
\tau+\tfrac12 y^2\le (y+F)(y+H),\qquad -2\tau=\mathbb E e_+ .
\]
The right side after subtracting \(y^2/2\) is concave in the three block
masses, so the two-real-law theorem extends the real bound to all
unitaries. Row signs handle improper real rotations.
[Two real block laws](RealSupport.lean)

## An inequality for quaternions of unequal norms

For arbitrary real \(q,r\in\mathbb R^4\), put \(p_i=q_i^2,s_i=r_i^2\),
\(\delta=(\sum p_i-\sum s_i)/2\), and let \(A_{1i}\) be half of the
difference of the sums of \(p+s\) over \(\{1,i\}\) and its complement
in one-based labels. The quartic
\[
\Phi=2(\prod q_i+\prod r_i)-\sum_i p_i s_i
\]
satisfies
\[
\Phi\le(|A_{12}|+|\delta|)(|A_{13}|+|\delta|).
\]
Exchanging the quaternions makes \(\delta\ge0\). Using zero-based
coordinates put \(X=p_0-s_3,\ Y=p_3-s_0,\ Z=p_1-s_2,\ W=p_2-s_1\).
Let \(P=\sqrt{p_0p_3}, P'=\sqrt{p_1p_2}, R=\sqrt{s_0s_3},
R'=\sqrt{s_1s_2}\). Then
\[
\Phi\le XY+ZW-(P-P')^2-(R-R')^2.
\]
Put \(m=\max(|X+Z|,|Y+W|)\), \(n=\max(|X+W|,|Y+Z|)\).
Since \(X+Y+Z+W=2\delta\), these are
\(|A_{12}|+\delta\) and \(|A_{13}|+\delta\).

If \(XY\le0\), at least one of \(X,Y\) is nonnegative.
For \(X\ge0\), \((X+Z)(X+W)=ZW-XY+2\delta X\ge\Phi\).
For \(Y\ge0\) use its complementary product. If \(ZW\le0\),
the same argument uses \(Z\) or \(W\) and \(XY-ZW\).
Each product has absolute value at most \(mn\).
When both pair products are positive and all four differences have the
same sign, they are positive because \(\delta\ge0\). Taking the larger
of \(X,Y\), say \(X\), gives \((X+Z)(X+W)\ge X^2+ZW\ge\Phi\).

It remains to take two pairs of opposite signs. The sign of \(P-R\)
is the sign of \(X,Y\), and \((P-R)^2\ge XY\) by the square
\((\sqrt{p_0s_0}-\sqrt{p_3s_3})^2\). Likewise \(P'-R'\) has the
opposite sign and its square is at least \(ZW\). Hence
\[
(P-P')^2+(R-R')^2\ge\tfrac12(\sqrt{XY}+\sqrt{ZW})^2,
\qquad
\Phi\le\tfrac12(\sqrt{XY}-\sqrt{ZW})^2.
\]
For the absolute coordinates \(x,y\) of one pair and \(z,w\) of the other,
we show \((\sqrt{xy}-\sqrt{zw})^2\le 2mn\).
Permuting either pair only interchanges \(m,n\). Take \(x\le y,z\le w\)
so \(m=\max(|z-x|,|w-y|)\le n=\max(|w-x|,|z-y|)\).
Interchange the pairs if needed for \(zw\ge xy\) and put \(\ell=y-x\).
When \(w\ge y\), then \(\ell\le n\) and
\[
\sqrt{zw}-\sqrt{xy}
\le\sqrt{(x+m)(y+m)}-\sqrt{xy}
\le\sqrt{m(m+\ell)}\le\sqrt{2mn}.
\]
The middle inequality follows by squaring after adding \(\sqrt{xy}\).
When \(w<y\), use \(zw\le(x+m)y\) and \(\ell\le m+n\) to obtain
\[
(\sqrt{(x+m)y}-\sqrt{xy})^2
=\frac{m^2y}{(\sqrt{x+m}+\sqrt x)^2}
\le m\max(m,\ell)\le2mn.
\]
The case \(m=0\) already has equal products. This proves the
unequal-norm inequality.

## Orthogonal tensor change of basis

For a proper rotation use unit spin coordinates
\(q=(a,b,c,d), r=(t,u,v,w)\). The tensor with slices
\[
T_0=\begin{pmatrix}-a&w\\v&b\end{pmatrix},\qquad
T_1=\begin{pmatrix}u&c\\d&-t\end{pmatrix}
\]
has pencil discriminant \(-2\Phi-B_0^2\), where \(B_0=q\cdot r\).
This holds for arbitrary quaternion norms. For unit quaternions
\(\Phi=\tau\) and \(y=|B_0|\). The two crossed roots are
\[
F=|ab-cd+tu-vw|,\qquad H=|ac-bd+tv-uw|.
\]
Here the actual signed minor for \(H\) is
\(-(ac-bd)\lVert r\rVert^2-(tv-uw)\lVert q\rVert^2\).
[DCF pencil and spin convention](HoldenTriples.md)

Apply the orthogonal Hadamard matrix \(2^{-1/2}\begin{pmatrix}1&1\\1&-1\end{pmatrix}\)
to each tensor index. The first index changes variables in the binary
determinant polynomial, and the last two act on both sides of each slice.
These changes preserve the pencil discriminant. In the transformed
tensor use the same signed slot convention to define \(q',r'\).

For the identities behind this change let \(Z=\operatorname{diag}(1,-1)\)
and \(X=\begin{pmatrix}0&1\\1&0\end{pmatrix}\). Half the tensor quadratic
forms of \(ZZZ,XXX,IZZ,ZIZ\) are respectively
\(\delta,B_0,A_{12},A_{13}\), where products denote tensor products.
Hadamard conjugation exchanges \(X,Z\). Consequently \(\delta'=B_0\),
\(B_0'=\delta=0\), and \(A_{12}',A_{13}'\) are
\(-ab+cd-tu+vw,\ -ac+bd-tv+uw\), by expanding the \(IXX,XIX\) forms.
Thus \(|A_{12}'|=F,\ |A_{13}'|=H\).
The discriminant identity gives \(\Phi'=\tau+y^2/2\).
The unequal-norm inequality applied to \(q',r'\) proves the claim.

## Cost consequences

The inequality is the same as \(2\tau\le y^2+2y(F+H)+2FH\).
With ordinary coefficients \(c,d,g\) on \(y^2,F^2,H^2\), the
DFF budget and spectral-cost proofs apply with \(y\) in the role
of the principal root. Hence the following are positive:
\[
(1+d)(1+g)+c(1-dg),\qquad
(c^2+c+1)(d+g)+1+c+(1+c-2c^2)dg .
\]
If a principal term \(a A^2\) has \(\tau\le A(y+F)\) from DCF,
we can first replace \(H\) by \(\min(H,A)\) in the CFF bound.
When the replacement is \(A\), its right side is at least
\(2A(y+F)\). This moves the coefficient \(a\) to \(g\) in the
same two positive polynomials. The matching DCF relation with
the other principal axis works in the opposite direction.

There is also a projection onto the principal axis compatible with
the DFF crossed roots \(F,G\). If its root is \(A\), replace it by
\(A'=\min(A,y+H)\). When \(A'=y+H\), the new DFF bound obeys
\[
(A')^2+2A'(F+G)+2FG
\ge (y+H)^2+2F(y+H)
\ge y^2+2y(F+H)+2FH\ge2\tau .
\]
When \(A'=A\), use the original DFF bound. The same clipping also
preserves \(\tau\le A'(y+F)\) when the original DCF relation holds.
If \(c'\) is any portion of the singleton coefficient \(c\) and
\(g\) is the coefficient on \(H^2\), then
\[
c'y^2+gH^2\ge \frac{c'g}{c'+g}(y+H)^2
\ge \frac{c'g}{c'+g}(A')^2
\]
for \(c'+g>0\). Thus the projected DFF budget may use the principal
coefficient \(a+c'g/(c'+g)\). The remaining singleton cost can stay
in a DCF budget or be moved to the compatible crossed coefficient
by clipping \(G\) at \(y\). In the latter case, the clipped DFF bound
follows from the preserved DCF relation.

The verifier checks the spin labels, tensor moments and determinant pencil
on the degree-four interpolation grid in the eight coordinates.
[Exact checker](HoldenCrossedBudget.py)

```sh
python -E -s -B -OO HoldenCrossedBudget.py
```
