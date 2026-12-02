# A five-axis budget in the Bernstein basis

Row \(18\) has axes \((0,1,3,9,10)\), two principal blocks, one
singleton, and two crossed pairs. Write \(a,b,c,d,f\ge0\) for its
coordinates and \(u=1-ab\). The principal budget supplies
\(0<u\le1\) and keeps the same unitary after dropping \(b\) and
replacing \(c,d,f\) by \(C=c/u,D=d/u,F=f/u\).
[Principal compression](FiveSectionProjection.lean)

Let \(q\) be the normalized matching polynomial. The exact identity
checked in Lean is

\[
12a\,q(a,b,c,d,f)=u(1+f)
 \sum_{j=0}^4 H_j(a,C,D,F)\,u^j(1-u)^{4-j}.
\]

The factors whose positive multiples are used in the middle
coefficients are the two crossed-pair bounds and the singleton
reciprocal bound on the compressed budget, together with \((1-a)^2\).
The four nonnegative residual tables have \(12,30,50,51\) entries.
They come from the integer coefficients in the original computation.
Lean checks the full displayed identity by polynomial normalization
and checks the residual signs by exact integer reduction.
[Original scaled computation](HoldenTwoPrincipals.py)

The coefficient \(H_4\) equals \(12a\) times a positive multiple of
the four-axis signed factor. For \(a>0\), this term gives strict
positivity even at \(u=1\), and the other terms are nonnegative.
When \(a=0\), the original polynomial has a direct expansion with
a positive constant and nonnegative coefficients. The theorem therefore
also covers zeros among the ordinary coordinates.
[Lean proof](FivePrincipalBernstein.lean)
