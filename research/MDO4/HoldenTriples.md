# Support with ten or more maximizing permutations

For any four-dimensional unitary, the signed mean of the real permutation
products of a complex matrix of rank at most two is at most their maximum
whenever at least ten permutations attain that maximum. This applies to
each ordered triple in lifted H2 and to each real support direction in the
determinant plane.

## Three-axis reduction

Let \(g=M-h\) be the gap between the maximum and the real score array.
If its signed mean is negative, the nonnegative block cone supplies an
exceptional ray of negative mean with all the contacts in its zero set.
Relabel this ray to \(e=(\#\mathrm{fix}+\chi)/2\) at the identity, where
\(\chi=C_{12,13}+C_{12,24}-C_{13,12}-C_{13,34}\). Write
\(\mathbb E e=-2\tau<0\). The thirteen zero labels of \(e\) determine
gap coordinates \(u_s\ge0\) after normalizing \(g_{1234}=2\).
The fourteen-term replacement gives
\[
g=e+\sum_s u_s R_s,\qquad \sum_s r_s u_s<2\tau .
\]
Here \(R_s\) varies one zero label, and \(r_s\) is its replacement weight.
The three double transpositions use principal pair indicators \(T_s\)
and the four selected three-cycles use diagonal singleton indicators.
For those seven labels \(R_s=T_s-e/2\) and \(r_s=\mathbb E T_s+\tau\).
The six four-cycles have \(R_s=T_s\) and \(r_s=\mathbb E T_s\) for their
cross-block indicators. Thus the strict budget implies that the sum
of the first seven \(u_s\) is less than two. The coefficient of \(e\)
in the ordinary block coordinates is \(\mu=1-\tfrac12\sum_{s=1}^7u_s>0\).
Dividing the gap by \(\mu\) gives
\[
g/\mu=e+\sum_s x_s T_s,\qquad x_s=u_s/\mu\ge0,\qquad
\sum_s x_s\mathbb E T_s<2\tau .
\]
At least ten contacts leave at most three positive coefficients.
[Block cone](BlockCone.py) · [Replacement and spectral equation](HoldenAxes.md)

Every spectral gap satisfies \(Q(g)=0\) for the homogeneous degree-nine
matching polynomial. The 286 three-label sets fall into 25 orbits under
the twelve simultaneous conjugations preserving \(e\) and their
compositions with \(\sigma\mapsto(23)\sigma^{-1}(23)\).
These moves preserve the weight and score problem by relabeling and
transposing the unitary and the score matrix. For 18 orbits covering
234 sets, \(Q(e+xT_i+yT_j+zT_k)\) has nonnegative ordinary coefficients
and constant four, so it is positive throughout the nonnegative region.
The remaining seven restrictions have the following factors that must
vanish. The other factors are nonzero for \(x,y,z\ge0\).
[Polynomial construction](IsoclinicGlobalClassical.md) · [Exact checker](HoldenTriples.py)

| Axes in order | Necessary vanishing factor |
| --- | --- |
| \(2143,3412,4321\) | \(2xyz-xy-xz-yz+1\) |
| \(2143,3412,1423\) | \(xy-z-1\) |
| \(2143,3412,3142\) | \(xy-1\) |
| \(2143,3412,4312\) | \((x+z+1)(xy-1)-x(x+1)z\) |
| \(1423,3241,4312\) | \(xyz-xy-x-y-z-1\) |
| \(2143,1423,4312\) | \(x^2z-xyz+xy+xz+x+y+z+1\) |
| \(2143,4312,3421\) | \((2x^2-x-1)yz-(x^2+x+1)(y+z)-x-1\) |

The first four rows use the principal product bound \(P_iP_j\ge\tau^2\)
for any distinct principal block masses \(P_i,P_j\). This holds for \(e\)
by conjugating the minus-sign convention with \((23)\). Rows two through
four imply \(xy\ge1\), hence \(xP_i+yP_j\ge2\tau\). In the first row let
\(x\) denote the largest coefficient by symmetry. It must be at least
\(1/2\), since \(xy+xz+yz-2xyz=1\). Then
\(x(y+z)=1+(2x-1)yz\ge1\). If \(P_i>0\) is the block for \(x\), the
expected cost is at least \(xP_i+(y+z)\tau^2/P_i\ge2\tau\).
[Principal product bound](SpectralOrbit.md) · [Two principal axes and one additional block](SpectralOrbitTen.md)

## Matrix bounds for the remaining three rows

Write \(B_{ia}\) for a singleton mass and \(C_{ij,ab}\) for an
unordered pair mass. Use one-based labels and their nonnegative roots
\[
A=\sqrt{C_{12,12}},\quad b_1=\sqrt{B_{11}},\quad b_2=\sqrt{B_{22}},
\quad F=\sqrt{C_{13,14}},\quad G=\sqrt{C_{13,23}} .
\]
The following inequalities suffice for the last three rows, respectively:
\[
\begin{aligned}
2\tau&\le F^2+2b_1 b_2+2F(b_1+b_2),\\
\tau&\le A(b_1+F),\\
2\tau&\le A^2+2A(F+G)+2FG.
\end{aligned}
\]
We prove them for proper real rotations. Changing a row sign preserves
all block masses, giving the same bounds for improper rotations. Each
right side is concave in the block masses by concavity of the geometric
mean. The inequalities therefore extend to complex unitaries using the
two-point mixture of real block laws, since \(\tau\) is linear.
[Two real block laws](RealSupport.lean)

Use unit spin coordinates \(q=(a,b,c,d), r=(t,u,v,w)\) in
\(y\mapsto q y\overline r\). Set \(S=at+bu,\ T=cv+dw\),
\(f=ab-cd,\ k=tu-vw\), and \(L=a^2+b^2,\ R=t^2+u^2\). The spin identities
give
\[
\begin{gathered}
A=|L+R-1|,\quad b_1=|S+T|,\quad b_2=|S-T|,\quad
F=|f+k|,\quad G=|f-k|,\\
\tau=2(abcd+tuvw)-(a^2t^2+b^2u^2+c^2v^2+d^2w^2).
\end{gathered}
\]
In particular the crossed minors \(13,14\) and \(13,23\) have signs
\(-(f+k)\) and \(-(f-k)\). The spin computation checks the squared
diagonal sum and \(\chi=-8(abcd+tuvw)\), which fixes the plus sign
in the formula for \(\tau\). [Spin identities](HoldenTriples.py)

We will use \(\sqrt{(m^2-p^2)(n^2-p^2)}\ge(m+p)(n-p)\) when
\(m\ge n\ge p\ge0\). For \(n>p\), squaring and canceling the positive
factor \((m+p)(n-p)\) reduces this to \(2p(m-n)\ge0\).
For \(n=p\), both sides vanish.

### Two singletons and one crossed minor

Put \(P=ab+tu,\ Q_0=cd+vw,\ D=ab-tu,\ E=cd-vw\) and
\(p=\max(|S|,|T|)\). Then
\(\tau=((P+Q_0)^2-(D-E)^2)/2-S^2-T^2\). Using
\(b_1b_2=|S^2-T^2|\) and \(b_1+b_2=2p\), the first bound is
equivalent to
\[
P Q_0-(D-E)^2/4\le p(p+|P-Q_0|).
\]
This holds if \(P Q_0\le0\). Otherwise let \(m=\max(|P|,|Q_0|)\)
and \(n=\min(|P|,|Q_0|)\). If \(n\le p\), use
\(P Q_0=n(n+m-n)\le p(p+m-n)\).

If \(n>p\), the quantities
\(P^2-S^2=(a^2-u^2)(b^2-t^2)\) and
\(Q_0^2-T^2=(c^2-w^2)(d^2-v^2)\) are positive.
Each pair of squared-coordinate differences has one sign, and the
two pairs have opposite signs since the differences sum to zero.
A positive first pair gives \(|ab|>|tu|\), so \(P,D\) have the same
sign. A negative pair gives the reverse comparison and opposite
signs. Likewise the second pair controls the signs of \(Q_0,E\).
Since \(P,Q_0\) have the same sign, \(D,E\) have opposite signs.
Also \(D^2-(P^2-S^2)=(at-bu)^2\) and
\(E^2-(Q_0^2-T^2)=(cv-dw)^2\). Therefore
\[
(D-E)^2/4\ge |DE|
\ge\sqrt{(m^2-p^2)(n^2-p^2)}
\ge(m+p)(n-p).
\]
Subtract from \(mn\) to obtain the desired bound.

For this spectral factor, \(1/(1+x)+1/(1+y)+1/z=1\).
Cauchy–Schwarz on these three positive summands gives
\[
xb_1^2+yb_2^2+zF^2
\ge(b_1+b_2+F)^2-b_1^2-b_2^2\ge2\tau .
\]

### One principal block, one singleton and one crossed minor

Write \(A_0=L+R-1,\ B_0=S+T,\ F_0=f+k\). In this argument \(A_0\)
denotes the homogeneous difference of the two group square sums,
divided by two, so it is defined for arbitrary quaternion norms.
The determinant pencil of the two real tensor slices
\[
T_0=\begin{pmatrix}-a&w\\v&b\end{pmatrix},\qquad
T_1=\begin{pmatrix}u&c\\d&-t\end{pmatrix}
\]
has discriminant \(-2\tau-B_0^2\), by expanding
\(\det(xT_0+yT_1)\). Here \(\tau\) is the homogeneous quartic above.

For the last two tensor indices use the orthonormal vectors
\(e_{\epsilon,+}=(e_{00}+\epsilon e_{11})/\sqrt2\) and
\(e_{\epsilon,-}=(e_{01}+\epsilon e_{10})/\sqrt2\), for
\(\epsilon=\pm1\). At each such basis element let \(v\in\mathbb R^2\)
be its first-index coefficient vector. The triple
\(\ell(v)=(v_0^2+v_1^2,2v_0v_1,v_0^2-v_1^2)\) is null in the
bilinear form \(\langle x,y\rangle=x_0y_0-x_1y_1-x_2y_2\) and its
first coordinate is nonnegative. Let \(W_0,W_\epsilon,W_\eta,M\)
be half the sums of these four triples with respective signs
\(1,\epsilon,\eta,\epsilon\eta\). Twice the determinant of a
last-index matrix is the sum of its four squared basis coordinates
with signs \(\epsilon\eta\). Thus the negative discriminant
of the pencil is \(D=\langle M,M\rangle=2\tau+B_0^2\). The same
basis calculation gives \(W_\eta=(A_0,U,0)\) and \(W_\epsilon=(-F_0,B_0,V)\).
The third coordinate of \(W_\eta\) is half the difference of the two
quaternion square sums, which remains the formula for unequal norms.
[Exact tensor identities](HoldenTriples.py)

It suffices to treat \(\tau>0\), so \(D>0\). Two triples with first
coordinate at least the Euclidean norm of the other two coordinates
have nonnegative pairing by Cauchy–Schwarz. Both \(W_0+M,W_0-M\)
are sums of such triples, and either \(M\) or \(-M\) also has this
property. Hence \(D\le|\langle W_0,M\rangle|\). The null squares
in the four basis slots give
\(\langle W_0,M\rangle=-\langle W_\eta,W_\epsilon\rangle=A_0F_0+UB_0\).
The vectors \(W_\eta\pm M\) are differences of two null triples
in the same cone, so their squares are nonpositive. Adding gives
\(U^2-A_0^2\ge D>0\).

Apply to the first tensor index the determinant-one real matrix with
diagonal \(\cosh(s/2)\) and off-diagonal \(\sinh(s/2)\), where
\(\tanh s=-A_0/U\). The induced action on the first two triple coordinates
has diagonal \(\cosh s\) and off-diagonal \(\sinh s\). It preserves the
bilinear form and leaves the third coordinate fixed. The first and
third coordinates of \(W_\eta\) now vanish. The resulting quaternions
have equal norm, positive because \(D>0\), and after normalization
their principal block \(A\) is zero. The principal product bound yields
\(\tau'\le0\), also before normalization by homogeneity. The transformed
\(W_\epsilon\) has second
coordinate \(B_0'=(B_0+A_0F_0/U)\cosh s\). Consequently for \(h=|U|\),
\[
D=2\tau'+(B_0')^2\le\frac{(h b_1+A F)^2}{h^2-A^2}.
\]

Let \(X=AF,\ J=h b_1+X,\ K=b_1^2+2A b_1+2X\).
We have \(D\le\min(J,J^2/(h^2-A^2))\). If \(J>K\), then
\(h>b_1+2A\) and \(X<b_1(h-b_1-2A)\). This gives
\[
\begin{aligned}
K(h^2-A^2)-J^2
&=A b_1(2h^2-A b_1-2A^2)
  +X(2h^2-2A^2-2b_1 h-X)\ \ge 0 .
\end{aligned}
\]
For the second bracket, substitute the upper bound on \(X\) to get
\((2h-b_1)(h-b_1)-2A^2+2A b_1\ge0\).
Thus either \(J\le K\) or \(J^2/(h^2-A^2)\le K\).
Subtracting \(b_1^2\) from \(D\le K\) proves \(\tau\le A(b_1+F)\).

The vanishing spectral factor forces \(x>0\) and
\(z=1+1/x+s\), \(y=x+1+1/x+(x+1)^3/(x^2s)\) for \(s>0\).
By the arithmetic–geometric mean inequality,
\[
yb_1^2+zF^2\ge(b_1^2+F^2)/x+2b_1F(x+1)^{3/2}/x
\ge(b_1+F)^2/x.
\]
Adding \(xA^2\) gives cost at least \(2A(b_1+F)\ge2\tau\).

### One principal block and two crossed minors

Let \(P=F+G=2\max(|f|,|k|)\), \(Q_1=|F-G|=2\min(|f|,|k|)\).
Write \(p_i=q_i^2\) and \(s_i=r_i^2\), with indices \(0,1,2,3\).
Split the coordinates into the first and last pairs. Let \(H_w,H_c\)
be the minimum of \(\sum_i p_i s_{\pi(i)}\) over matchings that
preserve or exchange the two pairs, respectively. The actual overlap
is at least \(H_w\). Pairing square differences gives
\[
\tau\le(L-R)^2/2-f^2-k^2,\qquad
\tau\le A^2/2-f^2-k^2+H_c-H_w .
\]
For the first bound, the exact expansion of \(\tau+f^2+k^2\) is
\((p_0-s_1)(p_1-s_0)+(p_2-s_3)(p_3-s_2)\).
The two factor sums are \(L-R\) and \(R-L\). For the second bound,
choose a cross matching attaining \(H_c\) and interchange its images
inside each pair in this expansion. The two factor sums now have
absolute value \(A\). The correction from the cross overlap back to
the actual overlap is at most \(H_c-H_w\).

If \(L,R\) are on the same side of \(1/2\), the first bound suffices
because \(|L-R|\le A\). Otherwise exchange the quaternions if needed
and take \(\theta=2L-1\ge0,\ \phi=1-2R\ge0\). Then
\(A=|\theta-\phi|/2\), \(|L-R|=A+\min(\theta,\phi)\).
For \(\min(\theta,\phi)\le P\), the first bound gives
\(2\tau\le A^2+2AP+(P^2-Q_1^2)/2\).

If \(\min(\theta,\phi)>P\), write \(X,Z\) for the two absolute
within-pair coordinate differences in \(p\) and \(Y,W\) for those
in \(s\). The two minimum overlaps are obtained by matching larger
to smaller within the matched pairs. Subtracting gives
\(2(H_c-H_w)=\theta\phi-(X-Z)(W-Y)\).
Let \(\lambda=2(|ab|+|cd|)\le1\). The triangle inequality on the vectors
\((X,2|ab|),(Z,2|cd|)\) gives \(X+Z\le\sqrt{1-\lambda^2}\), while
\(X^2-Z^2\ge\theta-\lambda P>0\).
Using \((\theta-\lambda P)^2-(1-\lambda^2)(\theta^2-P^2)
=(\theta\lambda-P)^2\), we get \(X-Z\ge\sqrt{\theta^2-P^2}\).
Likewise \(W-Y\ge\sqrt{\phi^2-P^2}\) by reversing the two pairs of \(s\).
The square-root inequality at the start of the section then gives
\[
2(H_c-H_w)\le P(P+|\theta-\phi|)=P(P+2A).
\]
Inserting this in the second bound on \(\tau\) yields again
\(2\tau\le A^2+2AP+(P^2-Q_1^2)/2=A^2+2A(F+G)+2FG\).

The spectral relation requires \(x>1\). Put \(D=2x^2-x-1\),
\(a=(x^2+x+1)/D\). Then \(y,z>a\) and
\((y-a)(z-a)=x^2(x+2)^2/D^2\). Cauchy–Schwarz gives
\[
\begin{aligned}
xA^2+yF^2+zG^2
&\ge xA^2+a(F^2+G^2)+2FG\,x(x+2)/D\\
&=xA^2+\frac{x+1}{2(x-1)}P^2-\frac{Q_1^2}{2(2x+1)}\\
&\ge A^2+2AP+\frac{P^2}{2}-\frac{Q_1^2}{6}
\ \ge 2\tau .
\end{aligned}
\]
All three costs contradict the strict budget, completing the proof.

## Exact verification

Run `python -E -s -B -OO HoldenTriples.py` in this directory.
The checker reuses the degree-nine matching-polynomial evaluator.
In ordinary block coordinates, the grid with \(x,y,z\) given by
\(2(i,j,k)/300\) and \(i+j+k\le9\) stays in the positive reference
component after normalization at the identity. The 220 grid points
determine each restriction by triangular Newton interpolation.
The checker verifies the transposed Hessian congruence and the block
labels, counts the nonnegative restrictions, and verifies every
displayed mixed factor with its nonvanishing multiplier. It also checks
the spin and tensor-pencil identities on the analogous integer
simplex grid for their total degrees. [Checker](HoldenTriples.py)
