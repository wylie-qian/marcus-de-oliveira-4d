# Projecting the cost on the principal blocks

Let \(p_i\) be the three principal block masses of the unitary, and let
\(\tau=-\mathbb E_U e/2>0\). The genuine block bounds give
\(p_i p_j\ge\tau^2\) for distinct \(i,j\). Normalize \(A_i=p_i/\tau\).
For nonnegative coefficients \(a,b,c\), the existence of positive
\(A,B,C\) such that \(AB,AC,BC\ge1\) and \(aA+bB+cC<2\) is equivalent
to the union of the following regions.

- \(a,b,c\le1\) and \(a+b+c<2\).
- \(a\ge1\) and \(a(b+c)<1\), and the two cyclic choices.

These conditions describe exactly the projection of the three product
bounds. They are necessary for the full unitary problem. If \(a\ge1\),
the cost is at least \(aA+(b+c)/A\), so \(a(b+c)<1\). Conversely the
masses \(1/a,a,a\) work. If all coefficients are below one and their
sum is at least two, the numbers \(a+b-c,a+c-b,b+c-a\) are nonnegative.
Taking half their respective multiples of \(A+B,A+C,B+C\ge2\) gives
\(aA+bB+cC\ge a+b+c\). For sum below two the masses \(1,1,1\) work.
The Lean theorems are `principal_star_budget` and `principal_budget_region`.
[Principal masses](SpectralOrbit.lean) · [Lean proof](PrincipalBudget.lean)

For two principal axes the small region is the unit square. For three
it is the cube truncated by \(a+b+c\le2\). Cone from the origin to each
facet away from the origin. The square has two opposite edges. The
truncated cube has three triangles in the planes \(a_i=1\) and a fourth
in the plane \(a+b+c=2\). The large region handles every point where
some coordinate equals one. For all other positive points of the small
region the ray from the origin reaches its boundary farther along the
ray. Thus each point has barycentric coefficients with a positive
coefficient on the origin. If the other vertices are \(v_j\), the
substitution is \(\sum_j t_j v_j/(1+\sum_j t_j)\) with \(t_j\ge0\).
In a large region, say \(a\ge1\), set \(a=1+s\) and each other
principal coefficient equal to \(t_j/[a(1+\sum_j t_j)]\).
Clearing the positive denominators gives nonnegative integer coefficients
and a positive constant on every cell for the six supports listed in
`PROJECTED_CASES`. [Exact coefficient checker](HoldenPrincipalProjection.py)

## Three principal axes and two crossed blocks

Consider the five axes \(2143,3412,4321,3142,2413\) in that order.
Write \(x=a+b,\ y=ab\). The matching equation restricted to their
span has \(Q=4(1+a)(1+b)(1+d)(1+e)R\), where

\[
\begin{aligned}
R(x,y)&=(1+c)(1-y-cx+2yc)\\
 &\quad +(d+e)[1+c+c^2-y(c^2-c+1)-cx]\\
 &\quad +de(1-c)(1+2c-y-cx).
\end{aligned}
\]

The other variables \(c,d,e\) are held fixed in \(R\).
Move the coefficient \(x\) onto whichever of the \(a,b\) principal
blocks has the smaller unitary mass, zeroing the other coefficient.
This decreases the cost. The four-axis result at the resulting point
gives \(R(x,0)>0\). For these particular crossed blocks the genuine
three-axis cost bound gives \(G=(1+d)(1+e)+c(1-de)>0\).
The exact identity
\[
R(x,y)=(1-y)R(x,0)+yc(2-x)G
\]
proves positivity for \(x\le2\), since \(ab<1\). For \(x>2\) exchange
\(a,b\) to take \(a\ge1\). The principal bounds give
\(a(b+c)<1\), \(b<1\) and \(c<1\). The first bracket of \(R\)
is \(1-a(b+c)+(2a-1)bc>0\). The bracket multiplying \(d+e\) is
\(1-a(b+c)+c(1-b)+c^2(1-ab)+abc>0\). The last bracket is
\(1-a(b+c)+c(2-b)>0\). This proves the five-axis exclusion. The
degree-nine factorization is checked at the 2,002 points of the
determining simplex grid. `three_principal_crossed_pos` proves the
remaining real-variable argument in Lean.
[Four-axis result](HoldenFourAxes.md) · [Three-axis costs](HoldenChambers.md) · [Lean proof](PrincipalBudget.lean)

## Spending a part of the cost

If \(aP+R+S<2\tau\), \(P>0\), \(P R\ge h\tau^2\), and \(a,h,S\ge0\),
then \(u=1-ah>0\) and \(aP+S/u<2\tau\). The proof uses the square
\(h(aP-\tau)^2\). Removing two principal costs gives \(h=b+c\).
For \(\tau\le A(B+F)\), nonnegative \(s,t\) with \(s+t>0\) give
\[
A^2(sB^2+tF^2)\ge\frac{st}{s+t}\tau^2
\]
by expanding \((sB-tF)^2\). This permits some of a crossed block's
cost to be combined with singleton costs while the rest of that block
stays in a three-axis test. The Lean lemmas `reserve_principal_pair`,
`compress_principal_budget`, `compress_by_mass_bound` and
`harmonic_root_budget` give the scalar implications used here.
[Lean proofs](PrincipalBudget.lean) · [Fractional cost certificates](HoldenChambers.md)

For the six axes \((0,1,3,6,7,9)\), call their coefficients
\(a,b,c,d,e,f\). Delete the second principal coefficient \(b\)
with \(t=ab/(1-ab)\). The rescaled point \((a,C,D,E,F)\), where
\((C,D,E,F)=(1+t)(c,d,e,f)\), satisfies the smaller unitary budget.
In the following formulas write \(c,d,e,f\) for the *rescaled*
coordinates. After dividing the original matching polynomial by its
positive factor \(1+f+e+ef+d+df+c+cd\) in the original coordinates,
substitute \(b=t/[a(1+t)]\) and divide the four free coordinates by
\(1+t\). Clear positive powers of \(a,1+t\). The resulting polynomial
has degree four in \(t\). Its constant coefficient is a monomial times
the positive mixed factor of the five-axis restriction.

For each higher coefficient remove its common positive monomial
and integer content. Put \(J=c+f-acf\) and \(T=(1+c)(1+d)+e(1-cd)\).
The first coefficient dominates
\[
a(c+d)T+aef(a-c)^2+a(de+2c+cd)J
\]
coefficientwise. The second dominates \(a(e+c)J\).
Both \(J,T\) are nonnegative on the rescaled budget.
The third and fourth coefficients are themselves nonnegative
coefficientwise. Thus the constant term supplies strict positivity.
The checker verifies integer division, the constant slice and all four
coefficient claims against the matching polynomial.
[Exact checker](HoldenPrincipalProjection.py) · [Block inequalities](HoldenChambers.md)
