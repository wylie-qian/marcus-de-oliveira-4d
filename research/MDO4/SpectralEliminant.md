# Polynomial elimination of the common height

Write \(C(g)=g^T H(g)g\), \(J=H(\mathbf1)\), and \(K(g)=g^T Jg\).
Let \(d_i(g)\) be the height coefficients of \(\det(XJ-H(g))\).
In the integral basis \(E\), the first four columns of \(J'=E^TJE\)
give a principal block of determinant one and the last ten columns
vanish. The last basis column is \(\mathbf1\). Let \(W(g)\) be the
compression of \(H'=E^TH(g)E\) to the nine columns indexed by \(4,\ldots,12\).
[Integral basis](SpectralHeight.lean)

Put \(P=XJ'-H'\), \(c=E^{-1}g\), and \(s=13\). The matching polarization
gives \(H(g)\mathbf1=Jg\), so \(P_{\cdot s}=-J'c\). Replacing the last
column by \(X P_{\cdot s}+Pc=-H'c\) multiplies the determinant by
\(X+c_s\). The coefficient of \(X^4\) in the new determinant equals
\(d_3(g)\), since the original determinant has height degree at most three.

The new pencil has height terms only in its first four columns. Its
coefficient of degree four is obtained by taking the height term in
all four columns. In this coefficient matrix the upper left block
has determinant one and the lower left block is zero. The lower
right block has upper left submatrix \(-W(g)\) and last row zero
except for the entry \(-(H'c)_s=-K(g)\). The two signs cancel, giving
\[
d_3(g)=K(g)\det W(g).
\]
Lean proves this identity over every commutative ring.
[Coefficient proof](SpectralEliminant.lean)

The resulting eliminant is
\[
\mathcal E(g)=27K(g)^2d_0(g)+9C(g)K(g)d_1(g)
  +3C(g)^2d_2(g)+C(g)^3\det W(g).
\]
For \(K(g)\ne0\) in characteristic zero,
\[
\mathcal E(g)=27K(g)^2\det H\!\left(\frac{C(g)}{3K(g)}\mathbf1-g\right).
\]
The formula is polynomial in \(g\) also at \(K(g)=0\). Its total
degree is at most eighteen, as \(d_i\) has degree at most \(14-i\),
the compression determinant has degree at most nine, and \(K,C\)
have degrees two and three. The same bound applies after affine
substitution of ordinary block coordinates.

The matching quadrics force \(\mathcal E(g)=0\) for rank-two real-score
gaps with \(K(g)\ne0\). On any affine slice, an identity
\(\mathcal E(g)=-27Q(g)^2\) reduces to equality of two polynomials of
degree at most eighteen, which can be checked by exact interpolation.
[Rank-two matching equations](SpectralCubic.lean)
