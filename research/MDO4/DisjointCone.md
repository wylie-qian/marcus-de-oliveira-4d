# Two six-axis signs from the projected five-axis budget

Rows 24 and 28 have axes \((0,1,3,4,11,12)\) and \((0,1,3,6,9,10)\). Retain principal axis 1 in row 24 and principal axis 0 in row 28. Write \(a\) for that coefficient, \(b\) for the deleted principal coefficient, and \(y,v,f,g\) for the other four. With positive coefficients on the true strict budget, define

\[
u=1-ab>0,\qquad T=ab/u,\qquad 1+T=1/u.
\]

Compression and physical relabeling send \((a,Y,V,F,G)=(a,y/u,v/u,f/u,g/u)\) to a genuine strict five-axis budget on \((0,3,5,9,10)\). The two stabilizer elements are 2 and 1 in the Lean table. [Unitary projection and inverse](DisjointProjection.lean) · [Five-axis sign](FiveCompleteSigns.lean)

Both rows use four nonnegative polynomials on the same projected budget. They are \(J_1=Y+F-aYF\), \(J_2=V+G-aVG\), \(\Delta=(1+F)(1+G)+a(1-FG)\), and \((1+F)(1+G)\Psi\), where \(\Psi=(a^2+a+1)(F+G)+a+1-(2a^2-a-1)FG\). The two DCF inequalities give the first two signs. The DFF inequality and its spectral consequence give the last two. [Four generators](DisjointConeGenerators.lean)

Let \(M=6\) for row 24 and \(M=7\) for row 28. The polynomial \(a^2(1+T)^M q\), expressed in the projected coordinates, has constant coefficient \(a^2q_{43}\), where \(q_{43}\) is the strictly positive matching factor for the five-axis budget above. There are respectively five and six nonzero higher coefficients in \(T\). Each is a nonnegative polynomial combination of the four generators after writing \(a=1+s\) when \(a\ge1\), or \(a=s/(1+s)\) when \(a<1\), and clearing positive denominators. The two intervals include every positive \(a\) and the shared endpoint is evaluated in the first. [Interval certificate](UnitIntervalCone.lean) · [Constant coefficient](DisjointConeHead.lean) · [Row 24](DisjointConeRow24.lean) · [Row 28](DisjointConeRow28.lean)

The generator reads the two original integer sections, checks the common constant term against row 43, and recomputes every coefficient and every nonnegative remainder with rational arithmetic. The largest clearing multiplier among the 22 conic certificates is 18. Run `python -E -s -B research/MDO4/DisjointConeData.py OUTPUT_DIRECTORY` to reproduce 14 Lean files. [Generator](DisjointConeData.py) · [Exact rational weights](disjoint-compressed-weights.json)

The five-variable constant coefficient also has a direct proof from the two possible orders of the singleton coordinates. Its three-coordinate face polynomial is the spectral consequence of the crossed-pair cost. On a four-coordinate face write
\[
B=a^2c+(1+a)(1+b+c)-abc,\qquad C=1+a+(1+a+a^2)(c+d)+(1+a-2a^2)cd,
\qquad T=(a^2+a+1)c+a+1.
\]
The joint-cost bound gives $b+c-abc\geq0$, so $B=1+a+a(b+c)+a^2c+(b+c-abc)>0$. The crossed-pair cost gives $C>0$. For the signed four-coordinate face factor $R$, the checked identity
\[
TR=B\big((1+c)C+bT(1+d)\big)+ba^2cd(ac-a-c-1)^2
\]
proves $R>0$. The same factor occurs on two different faces of section 43. The two singleton orders now give $q_{43}>0$ on its projected unitary budget, hence $a^2q_{43}>0$ for $a>0$. [Ordered five-variable proof](DisjointOrderedHead.lean) · [Four-coordinate identity](FourAxisFactors.md)

The homogeneous chart identity can be checked by interpolating the first coordinate and evaluating the other five at mixed-radix integer points. The coordinate degree bounds are $(8,10,3,3,2,2)$ for section 24 and $(9,11,3,3,2,2)$ for section 28. The sums of the two coefficient bounds fit in 16 and 17 bits, respectively. Lean checks the degree bounds and each interpolation value separately, then applies the identity to the original unitary coordinates. Combined with the positive constant coefficient and the nonnegative higher coefficients, this proves the budget on both full supports. [Mixed-radix identities and both signed budgets](TwoPrincipalDisjointSections.lean)
