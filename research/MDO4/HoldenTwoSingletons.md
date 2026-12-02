# Eight contacts with two singleton axes and three crossed pairs

The eight-contact class with positive gap axes \(1423,3241,3142,4312,4123\)
satisfies the support bound for every four-dimensional unitary. The proof
uses the two-singleton and one-crossed-pair budget from the three-axis
theorem and a squared difference of the two singleton coefficients.
[Remaining contact tests](ContactBudgets.md) · [Three-axis bounds](HoldenTriples.md)

Normalize the exceptional coefficient to one and write \(a,b,c,d,f\ge0\)
for the ordinary block coefficients in this order. Their block masses are
\(B_{11},B_{22},C_{12,13},C_{13,14},C_{14,34}\), with one-based labels.
Set \(\tau=-\mathbb E_U e/2>0\). The strict violation budget stays strict
when \(c,f\) are set to zero. For \(y=\sqrt{B_{11}}, z=\sqrt{B_{22}}\)
and \(F=\sqrt{C_{13,14}}\), the corresponding three-axis matrix bound is
\[
2\tau\le(y+z+F)^2-y^2-z^2 .
\]
Define \(T=(1+a)(1+b)+d(1-ab)\). If \(T\le0\), then \(d>0\) and
\(1/(1+a)+1/(1+b)+1/d\le1\). By Cauchy–Schwarz this would give
\[
ay^2+bz^2+dF^2\ge(y+z+F)^2-y^2-z^2\ge2\tau .
\]
Thus \(T>0\) under the strict budget.

With \(K=(1+a)(1+b)\), the matching polynomial on this slice is \(Q=4PR\),
where
\[
\begin{aligned}
P &= K+c(1+b+d+f)+d(1+f)+f(1+a),\\
R &= \bigl(K+(1+b)c+(1+a)f\bigr)T
      +K\bigl(d(ac+bf)+cf\bigr)+cdf(a-b)^2 .
\end{aligned}
\]
Here \(P>0\). The first term of \(R\) is positive and the others are
nonnegative. This contradicts \(Q=0\) for a spectral gap throughout the
strict budget. [Spectral equation](HoldenAxes.md)

The checker verifies the factorization at all 2,002 lattice points of
total degree at most nine, with ordinary coefficients
\(2(i_1,i_2,i_3,i_4,i_5)/300\). After normalization at the identity the
sample gaps stay in the positive reference component. The degree-nine
interpolation basis determines the polynomial throughout this slice.
[Exact evaluator](IsoclinicGlobalClassical.md) · [Checker](HoldenTwoSingletons.py)

```sh
python -E -s -B -OO HoldenTwoSingletons.py
```
