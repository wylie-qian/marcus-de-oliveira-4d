# Two disjoint singleton and crossed-pair costs

The seven-contact supports \((0,1,3,4,11,12)\) and \((0,1,3,6,9,10)\)
each have a principal block compatible with two disjoint singleton
and crossed-pair groups. The same principal block satisfies the DFF
bound with the two crossed pairs. The pivot is principal 1 in the
first case and principal 0 in the second.

Call its coefficient \(a\), the other principal coefficient \(b\),
and the remaining coefficients \(y_1,y_2,z_1,z_2\), with \(y_i,z_i\)
the compatible singleton and crossed pair. Let \(u=1-ab>0\). The
genuine matrix bounds and `principal_disjoint_harmonic_star` imply
\[
 h_i=\frac a u\,\frac{y_i z_i}{y_i+z_i}>0,\qquad h_1+h_2<1 .
\]
Both groups reserve cost against the same principal mass. The disjoint
terms can be added before applying the strict budget. Write
\(h_i=t_i/(1+t_1+t_2)\). For arbitrary \(v_i=y_i/z_i>0\),
\[
 y_i=\frac{u h_i(1+v_i)}a,\qquad
 z_i=\frac{u h_i(1+v_i)}{a v_i}.
\]
The two ordered principal triangles, the large-\(b\) chamber and
the case \(a=1\) all give nonnegative coefficients in this substitution.
[Combined budget in Lean](PrincipalBudget.lean) · [Principal charts](HoldenPrincipalProjection.md)

## The large pivot

Suppose \(a=1+s>1\), with \(b=x/[a(1+x)]\). The crossed-pair budget
after removing the other principal coefficient gives
\[
 (1+z_1/u)(1+z_2/u)+a(1-z_1z_2/u^2)>0 .
\]
Put \(Z_i=az_i/u\). If some \(Z_i\le1\), the formulas above apply
with \(v_i=h_i/(1-h_i)+w_i\), \(w_i\ge0\), while the other ratio is
free. These give two further nonnegative expansions.

If both \(Z_i>1\), put \(Z_1=1+v\), \(Z_2=1+w\). Multiplying the
crossed-pair polynomial by \(a^2\) gives
\[
 H+v+w-svw>0,\qquad H=(1+a)(1+a^2).
\]
Recover the remaining coordinates by \(z_i=uZ_i/a\) and
\(y_i=uh_iZ_i/[a(Z_i-h_i)]\). These denominators are positive because
\(Z_i>1>h_i\). For \(sv<1\) use \(v=r/[s(1+r)]\) and arbitrary
\(w>0\). For \(sv=1\) use \(v=1/s\) and arbitrary \(w>0\).
For \(sv>1\) set \(\lambda=sv-1\), giving
\[
 v=(1+\lambda)/s,\qquad w=(H+v)t/[\lambda(1+t)] .
\]
The two charts \(\lambda=a^2/(1+r)\) and \(\lambda=a^2(1+r)\)
cover every positive \(\lambda\), including equality. Expanding both
full matching polynomials in these ten charts verifies nonnegative
coefficients and a strictly positive term on every allowed face.
The two checks use only positive denominators and exact integers.
[Standard-library verifier](HoldenDisjointPairProjection.py) · [Reduced chart maps](disjoint-pair-maps.json)
