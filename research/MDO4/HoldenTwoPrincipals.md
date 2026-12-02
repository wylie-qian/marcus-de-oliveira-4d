# Two further eight-contact classes with principal axes

The two five-axis restrictions below satisfy the support bound for every
four-dimensional unitary. Both use the same deduction from the cost of
the two principal blocks. [Remaining contact tests](ContactBudgets.md)

Write \(a,b,c,d,f\) for the ordinary block coefficients after normalizing
the exceptional coefficient to one. Let \(A^2,B^2\) be the masses of
\(C_{12,12},C_{13,13}\), with coefficients \(a,b\). Set
\(\tau=-\mathbb E_U e/2>0\) and let \(E\) be the cost of the other three
axes. The strict budget is \(aA^2+bB^2+E<2\tau\). The principal bound
\(\tau\le AB\) gives \(ab<1\). Set \(u=1-ab>0\). Since
\((a\,ab)A^2+bB^2\ge2\tau ab\), subtracting this cost proves
\[
aA^2+E/u<2\tau.
\]
Thus we may delete the second principal block and keep the coefficient
\(a\), while enlarging all three remaining coefficients by \(1/u\).
[Principal product bound](SpectralOrbit.md)

## Two principal blocks, two singletons and one crossed pair

For axes \(2143,3412,1423,3241,4312\), the last three masses are
\(B_{11},B_{22},C_{13,14}\). Write
\[
\begin{gathered}
r=ab,\quad v=c+d,\quad p=cd,\quad K=1+v+p,\quad W=K+f,\\
T(c,d,f)=K+f(1-p),\qquad L=T+r(v-r),\\
G(u)=(p+2-u-v)f^2+
\bigl[p(4-2u-v)+v(2-u-v)+2\bigr]f+(u+v)K .
\end{gathered}
\]
The matching polynomial satisfies the checked identity
\[
Q/4=K\bigl[W L+aG(u)+a^2fT\bigr]+b(p+v+u)W^2.
\]
The two-singleton bound gives \(T(c,d,f)>0\) on the original strict
budget and \(T(c/u,d/u,f/u)>0\) on the enlarged one. Indeed, a
nonpositive value of \(T\) implies that the sum of the reciprocals
of \(1+c,1+d,f\) is at most one. Cauchy–Schwarz then bounds that
three-axis cost below by the CCF matrix bound for \(2\tau\).
In particular,
\[
L-u^3T(c/u,d/u,f/u)
=(1-u)p+(2-u-u^2)(v+u)+(1-u^2)f\ge0
\]
gives \(L>0\). [Two-singleton matrix bound](HoldenTriples.md)

Put \(\Xi=f(2p+v+f)-K\). If \(\Xi\le0\), then \(G(u)\ge0\), since
\[
G(u)+v\Xi=(p+2-u)f^2+
\bigl[p(4-2u+v)+v(2-u)+2\bigr]f+uK\ge0 .
\]
If \(v<r\), the displayed coefficients of \(G(u)\) are directly
nonnegative because \(v<r\le1\) and \(u+r=1\). These cases give \(Q>0\).
Otherwise \(L\ge T\) and \(G(u)=G(1)+r\Xi\ge G(1)\). Hence
\(Q\) is at least its value after setting \(b=0\). That four-axis
restriction is strictly positive under the budget with \(b\) deleted.
[Four-axis restriction](HoldenFourAxes.md)

## Two principal blocks, one singleton and two crossed pairs

For axes \(2143,3412,1423,4312,3421\), the last three masses are
\(B_{11},C_{13,14},C_{13,23}\), with square roots \(y,x,z\) respectively.
Write \(C=c/u,\ D=d/u,\ F=f/u\). The enlarged budget above permits
the following positive polynomials:
\[
\begin{aligned}
J&=C+D-a CD,\\
\Delta&=(1+D)(1+F)+a(1-DF),\\
\Psi&=(a^2+a+1)(D+F)+1+a+(1+a-2a^2)DF .
\end{aligned}
\]
For \(J\), use \(2\tau\le2A(y+x)\) and the arithmetic–geometric mean
bound on \(aA^2+C y^2+D x^2\). A strict budget forces
\(a<1/C+1/D\). For \(\Delta\), use
\(2\tau\le(A+x+z)^2-x^2-z^2\), the DFF matrix bound.
If \(1/a+1/(1+D)+1/(1+F)\le1\), Cauchy–Schwarz would put
\(aA^2+D x^2+F z^2\) above that bound. Thus the reciprocal sum is
greater than one, which gives \(\Delta>0\). For \(\Psi\), delete
the singleton from the enlarged budget and use positivity of the
three-axis DFF matching factor. All these steps keep the same unitary.
[DCF and DFF bounds](HoldenTriples.md)

Let \(W=1+c+d\) and define
\[
\begin{aligned}
L_0={}&(2-u)c^2(1+f)+cd(1+f)+(3-u)cf+(2+u-u^2)c\\
     &+(u^2-2u+2)df+d+f+2u-u^2,\\
L_1={}&c(1+f)(1-d)+u df+(2-u)(d+f)+u,\\
L_2={}&c(d^2 f-df+d+f)+(1+d)(d+f-2df).
\end{aligned}
\]
Set \(S=WL_0+a(1+c)WL_1+a^2(1+c)L_2\) and \(N=(c+u)(1+f)W^2\).
The checked restriction is \(Q=4(1+f)(S+bN)\). In \(S,N\) replace
\((c,d,f)\) by \((uC,uD,uF)\), and form the polynomial
\[
\Theta(u)=\frac{aS+(1-u)N}{u}
=\frac{aQ}{4(1+f)u}.
\]
Both numerator terms have a factor \(u\) following the substitution.
The resulting total degree is at most twelve and the degree in \(u\)
at most four. At a point with both principal coefficients positive
we have \(0<u<1\). Write \(u=t/(1+t)\) and expand
\[
(1+t)^4\Theta(t/(1+t))=\sum_{j=0}^4 P_j t^j .
\]
The checker verifies that \(P_0\) has nonnegative coefficients and
constant one. Also \(P_4=\Theta(1)\), a positive multiple of the
matching polynomial on \((a,0,C,D,F)\). Its budget is strict by the
principal deduction and its positivity is the four-axis theorem.
[Four-axis restriction](HoldenFourAxes.md)

For the three other coefficients, the following multipliers of the
positive polynomials and the square leave a coefficientwise
nonnegative remainder when subtracted from \(12P_j\).

| \(j\) | Multiplier of \(\Delta\) | Multiplier of \(J\) | Multiplier of \(\Psi\) | Multiplier of \((1-a)^2\) |
| ---: | --- | --- | --- | --- |
| 1 | \(0\) | \(0\) | \(6a\) | \(0\) |
| 2 | \(12aD\) | \(0\) | \(24a+12aD+12aC\) | \(0\) |
| 3 | \(3CD\) | \(3D+3aD+12aCD+12aC^2+4a^2CF\) | \(8D+9CD+8C^2+30a+24aD+27aC+6aCD+4aC^2\) | \(4D^2F\) |

Thus \(P_j\ge0\) for all \(j\) and \(P_0>0\). The polynomial after
the substitution is positive, so \(Q>0\). A boundary with fewer
than five active axes is already covered by the four-axis theorem.

## Exact verification

On each restriction the checker compares the displayed formula with
the matching polynomial at 2,002 interpolation points. The ordinary
coefficients are \(2(i_1,\ldots,i_5)/300\) with \(\sum i_j\le9\).
After normalization at the identity the samples stay on the
positive reference branch. The degree-nine Newton basis makes this
a polynomial identity. The checker also reconstructs \(\Theta\)
by integer interpolation of total degree at most twelve, expands
the change of variable by the binomial theorem and verifies the
three middle coefficient remainders.
[Matching evaluator](IsoclinicGlobalClassical.md) · [Exact checker](HoldenTwoPrincipals.py)

```sh
python -E -s -B -OO HoldenTwoPrincipals.py
```
