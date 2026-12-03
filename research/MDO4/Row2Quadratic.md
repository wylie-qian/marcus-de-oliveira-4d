# An endpoint proof for section 2

Write the original row-2 factor in coordinates $(a,b,c,d,e,f)$ on
axes `(0,1,2,3,4,9)` as $q=Q_0+fQ_1+f^2Q_2$.
[Exact integer checker](Row2Quadratic.py)

The budget gives the shifted CCF bound at $(d,e,f)/u$, where
$u=1-a(b+c)\in(0,1]$. For positive singleton and crossed coordinates,
positivity of the bound is equivalent to
\[
\frac1{1+D}+\frac1{1+E+a}+\frac1F>1.
\]
The reciprocal sum increases when $D,E,F$ decrease. In particular
the shifted CCF bound holds at the original $(d,e,f)$ as well.
The polynomial is symmetric separately in $b,c$ and in $d,e$, and
the budget gives both CCF orientations. Order $b\ge c$, $d\ge e$, and
put $A=(1+d)(1+e+a)$ and $h=d(e+a)-1$. The original bound is
$A-hf>0$.

The checker verifies $Q_0>0$ throughout the principal budget and,
when $a<1$,
\[
(1-a+a^2)Q_1-(d+e+de)Q_2\ \ge\
2a^2(1-a)de(d-e)^2.
\]
For $a\ge1$, it verifies the simpler bound
$Q_1-(d+e+de)Q_2\ge0$. These checks use the five principal charts
under $b\ge c$. They consist of three simplices selected by the
principal budget and one chart each for $a\ge1$ and $b\ge1$. Clearing their
positive common denominators gives nonnegative integer coefficients
and, for $Q_0$, a positive constant in each chart.

The other certificate gives
\[
N=h^2Q_0+hA Q_1+A^2Q_2\ge0\qquad(h\ge0).
\]
For $e<1$, set $e=z/(1+z)$ and $d=(1+h)/(e+a)$ and clear powers
of $1+z$ and $a(1+z)+z$. For $e\ge1$, set $e=1+z$ and $d=e+x$.
Both changes give nonnegative integer coefficients across the five
principal charts. The first explicitly includes $h=0$. In the
second, $d\ge e\ge1$ and $a>0$ give $h>0$.

For $h\le0$, scale $d,e$ by a common $r\ge1$ until the product
$rd(re+a)$ equals 1. The checker identifies the radial form of $Q_2$
as $V_0+rV_1+r^2V_2-r^3V_3-r^4V_4$ with
$V_0,V_1,V_3,V_4\ge0$. For example, writing $s=b+c$ and $p=bc$,
\[
V_0=(1+s+p)\left[1-as-p+2ap+a(a+1)(1-p)\right]\ge0.
\]
Here $1-as-p+2ap$ is positive by the three principal star bounds,
as in the shared-singleton section. The radial expression divided
by $r^2$ is nonincreasing. At the boundary $h=0$ its sign follows
from $N=A^2 Q_2\ge0$. It follows that $Q_2\ge0$ throughout $h\le0$.

If $Q_2\ge0$, the second sign check implies $Q_1\ge0$ and the
strict constant suffices. If $Q_2<0$, we have $h>0$ and $0<f<A/h$.
The quadratic is concave on this interval. Its values at the
endpoints are $Q_0>0$ and $N/h^2\ge0$, giving strict positivity
throughout the open interval.

The checker also records an exact boundary for replacing the two
directional CCF inequalities by their average. Take
$(a,b,c)=(1/40,1/16,1/16)$ and compressed singleton coordinates
$(D,E)=(40,1/64)$. As the compressed crossed coordinate $F$ runs
from 100 to 128 the average CCF and the merged harmonic bound
are strictly positive, while one directional CCF bound is
strictly negative. The original factor at $(d,e,f)=u(D,E,F)$
changes sign, so the averaged relaxation contains a root.

`Row2Verified.evaluate_pos` is the Lean budget entry. It applies the
eight endpoint and eight constant and vertex checks for $a<1$ and
uses the existing harmonic proof for $a\ge1$. The integer checker
also covers the large-$a$ chart by the endpoint argument.
