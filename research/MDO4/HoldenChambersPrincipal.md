# Three principal blocks with two singletons and one crossed pair

The seven-contact class with positive ordinary axes
\((0,1,2,3,4,9)\) satisfies the support inequality for every
four-dimensional unitary. Write \(a,b,c,d,e,f>0\) for these coefficients
in zero-based contact order. Their block masses have nonnegative
roots \(A,B,C,X,Y,F_0\), with \(A,B,C\) principal. Put
\(\tau=-\mathbb E_U e_+/2>0\). A strict failure budget would give
\[
aA^2+bB^2+cC^2+dX^2+eY^2+fF_0^2<2\tau .
\]
The matrix inequalities \(AB,AC\ge\tau\) and
\(\tau\le A(\min(X,Y)+F_0)\) apply. The latter uses the two
compatible DCF bounds with the same principal and crossed blocks.
[Principal products and three-axis bounds](HoldenTriples.md)

## The large chamber for the DCF principal coefficient

Set \(s=d+e\) and \(h=sf/(s+f)\).
Weighted Cauchy–Schwarz gives
\(A^2(dX^2+eY^2+fF_0^2)\ge h\tau^2\).
Also \(A^2(bB^2+cC^2)\ge(b+c)\tau^2\).
The strict budget and arithmetic-geometric mean give
\[
a(b+c+h)<1.
\]
The projected principal budget therefore has \(u=1-a(b+c)>0\)
and \(h<u/a\). For \(a\ge1\) the parametrization is
\[
\begin{aligned}
a&=1+x,\quad (b,c)=\frac{(y,z)}{a(1+y+z)},\\
h&=\frac{u t}{a(1+t)},\quad
d=\frac{h(1+r)\omega}{1+\omega},\quad
e=\frac{h(1+r)}{1+\omega},\quad f=\frac{h(1+r)}r .
\end{aligned}
\]
Here \(x\ge0\) and \(y,z,t,r,\omega>0\).
The inverse uses \(r=(d+e)/f\), \(\omega=d/e\) and the strict bound
on \(h\), so the parametrization covers the chamber.

Substitute into \(Q\) and clear the positive denominators.
The exact coefficients are nonnegative. Setting \(t=0\) deletes
the three nonprincipal axes, so the resulting value is strictly
positive by the three-principal support calculation on the same
budget. The clearing factors remain positive at \(t=0\).
[Three-principal positivity](HoldenTriples.md) · [Exact coefficient checker](HoldenChambersPrincipal.py)

## The remaining principal chambers

The principal cost projection gives \(a,b,c\le1\) and \(a+b+c<2\),
or a large chamber with one coefficient at least one.
The case \(a\ge1\) was handled above. In the remaining large
chambers exchange \(b,c\) to put the large coefficient at \(b\).
The small region is covered by the cones from the origin to
the three triangular faces \(a=1,b=1,c=1\) and the triangular
face \(a+b+c=2\), with positive weight on the origin. The faces
\(b=1,c=1\) are equivalent under the same exchange.
[Principal projection and rational charts](HoldenPrincipalProjection.md)

Remove the costs \(bB^2,cC^2\) while retaining \(aA^2\).
The principal cost projection gives the strict budget on the
rescaled coefficients \((D,E,F)=(d,e,f)/u\).
Independently of the principal exchange, the symmetry exchanging
the singleton coefficients allows \(D\ge E\).
Shifting \(a\) to \(E\) in the CCF test gives
\[
(1+D)(1+E+a)+F(1-D(E+a))>0.
\]
Let \(L=E+a>0\). If \(DL\le1\), the ordering implies \(E<1\).
If \(DL>1\), the CCF bound is
\(F<(1+D)(1+L)/(DL-1)\).

Each of the four remaining principal charts is combined with the
following four CCF parametrizations. All variables in the table
are nonnegative, with finite denominators and positive \(D,E,F\).

| Region | \(D\) | \(E\) | \(F\) |
| --- | --- | --- | --- |
| \(DL<1\) | \(x/[L(1+x)]\) | \(y/(1+y)\) | \(z\) |
| \(DL=1\) | \(1/L\) | \(y/(1+y)\) | \(z\) |
| \(DL>1,\ E<1\) | \((1+x)/L\) | \(y/(1+y)\) | \((1+D)(1+L)z/[x(1+z)]\) |
| \(DL>1,\ E\ge1\) | \(1+y+x\) | \(1+y\) | \((1+D)(1+L)z/[(DL-1)(1+z)]\) |

In the high product region with \(E<1\), it suffices to allow
all \(x>0\) in this chart. The other charts cover the required
ordered coefficients as well. Substitute \(d=uD,e=uE,f=uF\)
and the principal chart into \(Q\). After clearing the positive
denominators, the resulting polynomial has nonnegative integer
coefficients in each of the sixteen charts.
Setting \(z=0\) deletes only the crossed axis. The clearing factors
remain positive, and the resulting five-axis restriction is
positive throughout the smaller strict budget.
Together these facts give \(Q>0\) throughout the six-axis strict
budget. Since spectral gaps satisfy \(Q=0\), support follows.
[Shifted CCF bound](HoldenFourAxes.md) · [Five-axis certificate](HoldenSubface.md) · [Exact checker](HoldenChambersPrincipal.py)

~~~sh
python -E -s -B -OO HoldenChambersPrincipal.py
~~~
