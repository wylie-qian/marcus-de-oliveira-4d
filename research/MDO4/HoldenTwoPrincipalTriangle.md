# Two principal blocks, one singleton and three crossed pairs

The seven-contact class \((0,1,3,8,9,11)\) satisfies the support
inequality for every four-dimensional unitary. In this order let the
ordinary block coefficients be \(a,b,c,f,d,g>0\). Write \(k=K/2\),
\(P=C/6\), \(q=Q/4\) for the invariants of the normalized gap.
The matching polynomial is invariant under exchanging \(a,b\) and
\(d,g\) together. [Contact order and cost setup](ContactBudgets.md)

## The matching equation forces a triangle

On scaling the three crossed coefficients by a common \(r>0\), write
\(q=\sum_{j=0}^5 q_j r^j\). The exact coefficient identity gives
\[
q_5=dfg(df+dg+fg)(a^2+b^2+c^2-2ab-2ac-2bc).
\]
The bracket is negative precisely when \(\sqrt a,\sqrt b,\sqrt c\)
are the sides of a nondegenerate triangle.

Under a strict unitary budget the principal bounds give \(u=1-ab>0\).
The axes \((0,3,9)\) and \((1,3,11)\) carry DCF bounds. Deleting the
other principal term in each gives \((a-u/c)d/u<1\) and
\((b-u/c)g/u<1\). The six charts that use both reciprocal bounds
apply with \(f\) free. The checker uses the three reciprocal ranges
for \(a\ge b\) with \(a\ge1\), then the three for \(b\le a\le1\).
In every chart \(q-q_5\) has nonnegative coefficients after
clearing the positive denominators, and a positive term on every
permitted boundary. The cubic height identity and \(P>0\) force
\(k\ne0\) for a genuine score. Such a score requires \(q=0\), hence
\(q_5<0\) under the strict budget and lies in the triangle region.
[Two DCF charts](HoldenDFFChambers.md)

## There is one simple radial root throughout the triangle region

For the rest of the proof retain \(ab<1\) and the triangle inequalities
and permit arbitrary positive crossed coefficients. Use \(A=\sqrt a\ge
B=\sqrt b\) and \(\sqrt c=A-B+2Bv/(1+v)\), \(v>0\).
When \(A\le1\), take \(A=1/(1+s)\), \(B=A/(1+t)\). When \(A\ge1\),
take \(A=1+s\), \(B=t/[A(1+t)]\). These substitutions cover the
ordered principal roots with \(AB<1\). Exchanging the principal and
crossed axes gives the other order.

The radial constant is \((1+a)(1+b)(1+c)^2(1+c-ab)>0\).
In both charts, every lower-degree contribution has nonnegative
coefficients except possibly the terms grouped as
\[
f^2(Ld^2+Mdg+Ng^2).
\]
The checker verifies \(L,N\ge0\) and \(M+2aL\ge0\) on both charts.
On the small chart, and on the parts of the large chart with
\(s\ge1\), \(t\le1\) or \(v\le1\), it also verifies \(aM+2N\ge0\).
If \(M<0\), these bounds give
\(Ld^2+Mdg+Ng^2\ge[-M/(2a)](d-ag)^2\). If \(M\ge0\), all three terms
are nonnegative. For the remaining large chart, with
\(0<s\le1,t\ge1,v\ge1\), substitute \(s=1/(1+x)\), \(t=1+y\),
\(v=1+z\). The polynomial \(4LN-M^2\) has nonnegative coefficients
after clearing denominators, so the quadratic is again nonnegative.
The equality \(s=0\) belongs to the small chart.

Hence \(q_0>0\), \(q_1,\ldots,q_4\ge0\) and \(q_5<0\). The function
\(q(r)/r^5\) decreases strictly from positive infinity to \(q_5\).
It has a unique positive simple root. The domain of \((A,B)>0\) with
\(AB<1\) is connected, as are the open triangle interval for
\(\sqrt c\) and the simplex of positive crossed directions of sum one.
The simple root varies continuously over this base. Its graph is
connected and includes both orders of the principal roots.

## The tangent at the root excludes a real matching score

The checked lower invariants are
\[
\begin{aligned}
k &= ab-ad-bg+df+dg+d+fg+f+g+1,\\
P &= cf+c+df+dg+d+fg+f+g+1.
\end{aligned}
\]
If \(a,b\le1\), then \(k>0\). Otherwise exchange the principal and
crossed axes to put \(a>1\) and \(b<1\). A nonpositive \(k\) requires
\(f+g<a-1\), since the coefficient of \(d\) is \(1-a+f+g\) and the
other terms are positive. In this range use
\((f,g)=(a-1)(i,j)/(1+i+j)\). After the large-principal triangle
substitution the cleared \(q\) has nonnegative coefficients and
a positive term. This proves \(k>0\) everywhere on the root graph.

At \((a,b,c,f,d,g)=(1/2,1/2,1/2,777/55,12,12)\) one has \(q=0\)
and \(P/k=192/185\). Omitting zero-based indices 11 and 13, the
principal twelve-by-twelve Hessian minor of \((P/k)\mathbf 1-g_{\rm gap}\)
is \(-374187404304580608/3543335640625\). By the simple-root
Hessian argument, the rank stays twelve and the product of the
nonzero eigenvalues stays negative on the connected graph. The tangent
restricts to a definite form on the Hessian kernel, excluding the
imaginary part of a complex matching score with that real part.
[Tangent criterion](HoldenTangent.md) · [Exact checker](HoldenTwoPrincipalTriangle.py)

```sh
python -E -s -B -OO HoldenTwoPrincipalTriangle.py
```
