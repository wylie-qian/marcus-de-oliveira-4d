# Four-axis reductions for the seven-contact problem

Every lifted spectrum with at least nine maximizing permutations
satisfies the support inequality for every four-dimensional unitary.
The checker covers all 51 four-axis symmetry classes on 715 exact
interpolation points per class. There are 29 direct coefficient tests,
eight principal-axis substitutions, and fourteen factorizations.
[Exact checker](HoldenFourAxes.py)

Use the zero-based order in \(\texttt{CONTACTS}\). For a sorted tuple of
four axes, write the gap as \(g=e+aT_1+bT_2+cT_3+dT_4\) with
\(a,b,c,d\ge0\). Here the \(T_i\) are the four corresponding ordinary
block indicators. The normalization fixes the coefficient of \(e\) at
one. Write \(\tau=-\mathbb E_U e/2>0\). The strict failure condition is
\[
\mathbb E_U(aT_1+bT_2+cT_3+dT_4)<2\tau .
\]
Because the block expectations are nonnegative, deleting any axis, or
scaling the remaining axes by a number in \([0,1]\), preserves this
strict condition. The real matching scores must have \(Q(g)=0\).
[Gap coordinates and spectral equation](SevenContacts.md)

For principal axes with coefficients \(x_i\), let \(p_i\) be the
corresponding principal block masses. The unitary bound
\(\tau\le\sqrt{p_i p_j}\) implies
\[
x_i\sum_{j\ne i}x_j<1
\]
where the sum is over other principal axes present in the gap. In
fact \(p_i x_i+(\tau^2/p_i)\sum_{j\ne i}x_j<2\tau\) follows from the
strict budget, and its left side is at least
\(2\tau\sqrt{x_i\sum_{j\ne i}x_j}\). In particular \(ab<1\) when
\(a,b\) are two principal-axis coefficients. [Principal block bound](SpectralOrbit.lean)

## Coefficient tests on 37 classes

The 24 symmetries fixing \(e\) partition the four-element axis sets into
51 classes. Interpolating \(Q\) in the four ordinary block coefficients
gives nonnegative coefficients in 29 classes, with \(Q(e)=4\).
In eight further classes choose a principal axis with coefficient \(x_i>0\).
For the other principal coefficients substitute
\[
x_j=\frac{t_j}{x_i(1+\sum_jt_j)},\qquad
t_j=\frac{x_i x_j}{1-x_i\sum_j x_j}\ge0 .
\]
This covers the strict principal inequality. After multiplying by
\(x_i^9(1+\sum_jt_j)^9\) to clear denominators, the checker finds
nonnegative coefficients and a strictly positive coefficient of
\(x_i^9\). When a coefficient vanishes and the active support drops
to three or fewer axes, the three-axis result applies directly.
[Three-axis support theorem](HoldenTriples.md)

## The sign-determining factors

The four-axis factorizations have the form \(Q=4PR\) with \(P>0\).
The checker gives \(P\) and the explicit positive combinations for
\(R\). The three-axis factors used below are
\[
\begin{aligned}
A(a,b,c)&=1-ab-ac-bc+2abc,\\
B(a,b,d)&=a^2d+(1+a)(1+b+d)-abd,\\
C(a,c,d)&=(a^2+a+1)(c+d)+1+a+(1+a-2a^2)cd,\\
D(b,c,d)&=(1+b)(1+c)+d-bcd .
\end{aligned}
\]
The factor \(A\) comes from three principal axes. The other three arise
from a principal axis with a singleton and a pair, a principal axis
with two pairs, and two singletons with one pair, respectively.
[Three-axis factors](HoldenTriples.py)

For \((0,1,2,3)\) and \((0,1,2,7)\), the principal inequalities themselves
make \(R\) positive. Indeed \(A>0\). If \(a,b,c\le1/2\), then
\(ab+ac+bc\le3/4\). Otherwise choose the largest coordinate \(a\) and
write \(A=1-a(b+c)+(2a-1)bc>0\). In \((0,1,2,3)\), the sum
\(t=ab+ac+bc<3/2\) follows by adding the three principal inequalities.
With \(s=a+b+c\) and \(u=abc\), the coefficients of \(d,d^2,d^3\) in \(R\)
are
\[
(1+a)(1+b)(1+c)(3-2t+3u),\qquad
s(3-t+u)+3+2t-t^2+3u,\qquad 1+s+t .
\]
All are positive. In \((0,1,2,7)\) the factor is
\((1+c+d)A+cd(1+c)(1-ab)\).

For the following cases the factorization is a positive multiple of
the listed three-axis factor plus a nonnegative remainder. The
checker displays these decompositions as sums and products. In
\((0,1,3,9)\), the additional terms use \(1-ab>0\).

| Four active axes | Three-axis factor | Deleted coefficient |
|---|---|---|
| \((0,1,3,9)\) | \(B(a,c,d)\) | \(b\) |
| \((0,3,5,9)\) | \(B(a,b,d)\) | \(c\) |
| \((0,3,5,11)\) | \(D(b,c,d)\) | \(a\) |
| \((0,3,7,9)\) | \(B(a,b,d)\) | \(c\) |
| \((0,3,8,9)\) | \(B(a,b,d)\) | \(c\) |
| \((0,7,9,10)\) | \(C(a,c,d)\) | \(b\) |
| \((3,4,5,8)\) | \(D(b,c,d)\) | \(a\) |
| \((3,4,7,9)\) | \(D(a,b,d)\) | \(c\) |
| \((3,4,9,10)\) | \(D(a,b,c)\) | \(d\) |

### Reductions using one-variable inequalities

For \((0,1,9,10)\), put \(s=c+d\), \(t=cd\) and \(u=ab<1\). The factor is
\[
R=(1-u)C(a,c,d)+u\,a[(1+a)s-2(a-1)t].
\]
Assume \(C>0\). The second summand is nonnegative if \(a\le1\). For
\(a>1\), strict negativity of its bracket would give
\(2(a-1)t>(1+a)s\). Since \(4t\le s^2\), this forces
\(s>2(1+a)/(a-1)\). Substituting the same lower bound on \(t\) into \(C\)
gives \(C<(a+1)-(a-1)s/2<0\). Thus \(R>0\) if the factor after deleting
\(b\) is positive.

For \((0,3,9,10)\), put \(u=1+a-ac\), \(T=(a^2+a+1)c+a+1\), and
\[
L=a(a-1)c(c-1)+2c+a^2+2a+2.
\]
The factor as a polynomial in \(b\) is
\[
R(b)=(1+c)C(a,c,d)+b[(1+c)u+T+dL]+b^2(1+d)u.
\]
Assume both factors \(C(a,c,d)>0\) and \(B(a,b,c)=T+bu>0\). If \(u\ge0\),
then \(L>0\). The product \(a(a-1)c(c-1)\) is nonnegative
when \(a,c\) are on the same side of one. For \(a\ge1\ge c\) it is at
least \(-a(a-1)/4\). For \(c\ge1\ge a\) it is at least \(-(1-a)c\),
because \(u\ge0\) gives \(a(c-1)\le1\). Hence \(R(b)>0\) in this case.
If \(u<0\), then \(0\le b<b_*=T/(-u)\). The quadratic is concave and
its endpoints obey
\[
R(0)>0,\qquad
R(b_*)=\frac{a^2cd(ac-a-c-1)^2}{-u}\ge0 .
\]
It follows that \(R(b)>0\) there as well. If \(R\le0\), delete \(b\) or
\(d\) according to which three-axis factor fails to be positive.

### Two singleton masses with a shifted coefficient

For \((0,3,4,9)\), let \(A,y,z,F\) be the nonnegative roots of
\(C_{12,12},B_{11},B_{22},C_{13,14}\), in one-based labels. The three-axis
matrix bounds give
\[
2\tau\le 2A(y+F),\qquad 2\tau\le 2(y+F)(z+F)-F^2 .
\]
Conjugation by \((12)(34)\) exchanges the singleton masses, preserves the
principal mass and sends the crossed pair to its complementary pair.
It preserves \(e\), so it gives the first bound with \(z\) in place of \(y\)
as well. [Matrix bounds](HoldenTriples.md)

For nonnegative coefficients \(b,c,d\) with \(D(b,c,d)\le0\), one has
\(d>0\) and \((1+b)^{-1}+(1+c)^{-1}+d^{-1}\le1\). Cauchy–Schwarz yields
\[
b y^2+c z^2+dF^2\ge (y+z+F)^2-y^2-z^2
=2(y+F)(z+F)-F^2.
\]
The strict budget \(aA^2+b y^2+c z^2+dF^2<2\tau\) therefore gives
\(T=D(b,c,d)>0\). Let \(z'=\min(z,A)\). We still have
\(2(y+F)(z'+F)-F^2\ge2\tau\). If \(z'=z\), this is the second matrix bound.
If \(z'=A\), the expression is \(2A(y+F)+2yF+F^2\) and the first bound
applies. The shifted cost \(b y^2+(c+a)(z')^2+dF^2\) is at most the
original cost, so the same argument gives \(T'=D(b,c+a,d)>0\).

Exchange \(b,c\) if necessary and take \(b\ge c\). With
\(L=(1+b)(1+c)+d\), the factorization reads
\[
R=L T'+a\bigl[cT+d\bigl(c(b-c)+b+1+d(1+(b-1)c)\bigr)+adT\bigr].
\]
Here \(1+(b-1)c\ge0\). For \(b\ge1\) every summand is nonnegative, and for
\(b<1\) use \((1-b)c\le1\) since \(c\le b\). Thus \(L T'>0\) and the
bracket is nonnegative. This class has \(R>0\) in the strict budget.

In all the reductions, a nonpositive three-axis factor gives
\(Q\le0\) on that smaller gap. Since \(Q(e)=4\), scaling its
coefficients continuously towards zero gives a three-axis gap with
\(Q=0\), still in the strict budget for the original unitary.

If a strict violation has at least nine maximizers, the block cone
reduction selects an exceptional ray of negative expectation whose
thirteen zero labels contain all those maximizers. At most four
ordinary coefficients remain positive. The four-axis certificates
either exclude the violation outright or pass it to the three-axis
theorem. Thus no such violation occurs. [Exceptional-ray reduction](SevenContacts.md)

```sh
python -E -s -B -OO HoldenFourAxes.py
```
