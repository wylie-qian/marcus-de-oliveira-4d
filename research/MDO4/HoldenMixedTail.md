# The last region of the mixed seven-contact class

On axes \((0,1,3,4,9,11)\), write \(a,b,c,d,e,f>0\) for the ordinary coefficients and \(u=1-ab>0\). Put \((C,D,E,F)=(c,d,e,f)/u\). The complementary charts handle \(C<2\), \(D\ge C\), or \(E\le 1+1/(C+a)\). Here assume \(C\ge2,\ D<C,\ E>1+1/(C+a)\). All charts keep the same original unitary and its strict budget. [Complementary charts](HoldenChambersMixed.md)

Let \(T(X,Y,Z)=(1+X)(1+Y)+Z(1-XY)\). Removing one principal cost from the strict budget and applying the unitary minor bounds gives
\[
 T(C,D+a,E)>0,\qquad a<1/C+1/E,\qquad b<1/C+1/F.
\]
The first inequality shifts principal \(a\) onto the other singleton using the compatible matrix bounds. The second follows from \(aCE<C+E\), the harmonic cost bound for axes \((0,3,9)\). The third uses axes \((1,3,11)\). Whenever \(bC>1\), the last inequality restricts \(F<C/(bC-1)\). In the charts below take \(F=w\) when \(bC\le1\) and \(F=Cw/[(bC-1)(1+w)]\) otherwise. [Unitary minor bounds](HoldenTriples.md) · [Shifted singleton inequality](HoldenFourAxes.md) · [Principal cost projection](PrincipalBudget.lean)

Set \(L=C+a\), \(\xi=L(E-1)-1>0\), and \(q=(1+L)^2/(CL-1)>0\). The identity \(\xi=q\) is equivalent to \(T(C,L,E)=0\).

## The interval up to the cutoff

For \(0<\xi\le q\), choose \(\xi=q/(1+h)\), \(E=1+(1+\xi)/L\), and \(D=Cr/(1+r)\). Here \(h\ge0\) includes the cutoff. Use \(C=2+k\) with \(k\ge0\) throughout. For \(a,b\) take the eight principal charts in the ordered-singleton calculation. They partition \(a<1\), \(b\ge1\), \(1\le a<C\), and \(a\ge C\), including the cut at \(bC=1\). Expanding the full eight-degree matching restriction after clearing denominators gives nonnegative coefficients in all eight charts. [Principal charts](HoldenChambersMixed.md#ordered-singletons-and-the-middle-interval)

## The interval above the cutoff

For \(\xi>q\) we have \(E>1+1/C\), since \(Cq-a=L(C+1)^2/(CL-1)>0\). Solve the shifted inequality for \(D+a\) and introduce
\[
 s=\frac{1+C+E}{C(E-1)-1},\qquad t=s-a.
\]
The denominator is positive, \(s<L\) is equivalent to \(\xi>q\), and \(Cs-1=(C+1)^2/[C(E-1)-1]>0\). Thus
\[
 \max(0,1/C-a)<t<C,\qquad 0<D<t,\qquad
 E=\frac{(1+C)(1+a+t)}{C(a+t)-1}.
\]
The harmonic inequality and \(E>1\) also give \(a<1+1/C\).
Set \(D=tr/(1+r)\). If \(a<1/C\) use \(t=(1/C-a+Ch)/(1+h)\). Otherwise use \(t=Ch/(1+h)\).

For \(bC\le1\), take the three choices \(a=x/[C(1+x)]\), \(a=1/C\), \(a=1/C+x/(1+x)\), independently of the two choices \(b=y/[C(1+y)]\) and \(b=1/C\). This gives six charts.

For \(bC>1\), split at \(a=1\) and \(b=1\). When \(a<1\) take the first three rows of the table. In each row \(b\) ranges either from \(1/C\) to \(1\), or from \(1\) to \(1/a\). When \(a\ge1\), \(ab<1\) gives the last row. These give seven charts. All parameters are nonnegative wherever the displayed denominators are positive and the original coefficients are strictly positive.

| Range | \(a\) | \(b\) |
| --- | --- | --- |
| \(a<1/C\) | \(x/[C(1+x)]\) | \((1+Cy)/[C(1+y)]\) or \((a+y)/[a(1+y)]\) |
| \(a=1/C\) | \(1/C\) | the same two choices |
| \(1/C<a<1\) | \((1+Cx)/[C(1+x)]\) | the same two choices |
| \(1\le a<1+1/C\) | \(1+x/[C(1+x)]\) | \((a+Cy)/[aC(1+y)]\) |

For each of the 21 charts the verifier checks the reduced rational map by cross multiplication and expands the matching polynomial at \((a,b,uC,uD,uE,uF)\). All nonzero coefficients are positive integers. On each possible parameter support where all six original coordinates and their denominators are positive, at least one positive monomial survives. This includes \(C=2\), \(\xi=q\), and admissible simultaneous principal equalities. The separate interpolation of the mixed restriction uses 5,005 points and returns 431 nonzero coefficients. Together with the complementary 69 charts, this proves \(Q>0\) throughout the strict budget for this class. [Verifier](HoldenMixedTail.py) · [Reduced rational maps](mixed-tail-maps.json) · [Full enumeration](ContactBudgets.py)
