# Seven contacts with two principal and two singleton axes

The six-axis class \(2143,3412,1423,3241,4312,3421\) satisfies the
support inequality for every four-dimensional unitary. The proof uses
the principal cost projection and an exact certificate on the
enlarged budget. [Remaining contact tests](ContactBudgets.md)

Normalize the exceptional coefficient to one. Let \(a,b,c,d,f,g\)
be the ordinary block coefficients in that order. Their masses are
\(A^2,B^2,x^2,y^2,m^2,n^2\), the nonnegative roots denoting the
two principal blocks, two diagonal cells and two crossed pairs
used in the three-axis DFF inequality. Set
\(\tau=-\mathbb E_U e/2>0\). Under a strict failure budget the
principal projection gives \(u=1-ab>0\) and
\[
aA^2+C x^2+D y^2+F m^2+G n^2<2\tau,\qquad
(C,D,F,G)=(c,d,f,g)/u.
\]
Here \(a,b>0\), since a lower-dimensional boundary is already covered.
[Two-principal projection](HoldenTwoPrincipals.md)

## Positive polynomials on the projected budget

The two DCF bounds give \(\tau\le A(\min(x,y)+m)\).
The singleton cost is at least \((C+D)\min(x,y)^2\).
Weighted Cauchy–Schwarz and the arithmetic–geometric mean inequality
give the positive polynomial
\[
J=C+D+F-a(C+D)F.
\]
The DFF estimate gives positivity of the following two polynomials
when \(H=G\):
\[
\begin{aligned}
\Delta(H)&=(1+F)(1+H)+a(1-FH),\\
\Psi(H)&=(a^2+a+1)(F+H)+1+a+(1+a-2a^2)FH .
\end{aligned}
\]
The same is true for \(H=G+C,\ G+D,\ G+C+D\).
Replace \(n\) by its minimum with the corresponding singleton roots
\(x\), \(y\), or both. The projected cost stays strict when the
corresponding singleton coefficients move to \(H\).
If the new root is a singleton root \(z\), the DFF upper bound
\(A^2+2A(m+z)+2mz\) is at least \(2A(m+z)\ge2\tau\), by DCF.
If it is \(n\), the original DFF inequality applies. The DFF proofs
of \(\Delta>0,\Psi>0\) require only this bound on \(2\tau\) and
the strict cost, so they apply after each clipping. [Three-axis bounds](HoldenTriples.md)

The two shifts \((C,D)\mapsto(C+a,D)\) and \((C,D+a)\) give
positive CCF polynomials \((1+C)(1+D)+F(1-CD)\) evaluated at the
shifted singleton coefficients. This follows by clipping the
corresponding singleton root at \(A\), then moving the principal
cost to that coefficient. [Shifted CCF bound](HoldenFourAxes.md)

The other polynomial generators in the certificate are squares and
positive factors of the proper ordinary restrictions with principal
axis \(a\) and some of \(C,D,F,G\). The projected budget remains
strict when further axes are deleted. Every selected factor has
constant one, so its positivity follows from positivity of that
restriction on the segment from the origin. The verifier obtains
these factors by exact division of the proper restrictions.
[Four-axis positivity](HoldenFourAxes.md) · [Five-axis positivity](HoldenChambers.md)

## The scaled restriction

Exact division gives \(Q=4(1+g)P(a,b,c,d,f,g)\) on the six-axis
support. Use \(b=(1-u)/a\) and let
\[
\Theta(u)=\frac{a}{u}P(a,(1-u)/a,uC,uD,uF,uG).
\]
This is a polynomial of degree seven in \(u\), as the checker
verifies by removing the power of \(a\) in the denominator and
checking cancellation of the constant in the numerator.
With \(u=t/(1+t)\), expand
\[
(1+t)^7\Theta(t/(1+t))=\sum_{j=0}^7P_j t^j .
\]
The lowest coefficient has nonnegative monomial coefficients and
constant one. The highest is \(\Theta(1)>0\), because setting \(u=1\)
gives the strict-budget five-axis restriction with \(b=0\).

For \(1\le j\le6\) the data give positive rational multiples of
monomials times the budget generators above. They also use
coefficients of the same transformation after setting one singleton
coefficient to zero. Either deletion gives the previously checked
two-principal, one-singleton and two-crossed-pair case, up to the
simultaneous relabeling \((12)(34)\) that exchanges the singleton axes. Each of
its transformed coefficients is positive or nonnegative under the
projected budget, as the proof of that case verifies. The present
checker reconstructs them by the same transformation. Subtracting
the listed terms from the six middle \(P_j\) leaves coefficientwise
nonnegative remainders. Thus \(\Theta>0\) and \(Q>0\), excluding
a spectral gap in the strict budget.
[Coefficients after one singleton deletion](HoldenTwoPrincipals.md)

The checker constructs the ordinary six-axis restriction from all
5,005 exact points of the total-degree-nine grid. The integer
matching-polynomial evaluator fixes the positive reference branch
at these points after normalization at the identity. Newton
interpolation and the binomial theorem give the transformed
coefficients. All stored multipliers and their remainders are
checked by exact rational arithmetic.
[Exact checker](HoldenSixTwoSingletons.py) · [Certificate data](six-two-singletons.json)

```sh
python -E -s -B -OO HoldenSixTwoSingletons.py
```
