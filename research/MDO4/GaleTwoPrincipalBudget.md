# Paired Plücker tests for the two-principal sections

The six-axis sections in `PairedTriangle38.budgetOn` and `PairedCycles46.budgetOn` pass the original unitary budget. The signed matching numerator gives the equation $q=0$ for a realized gap. The cubic relation for the height $m$ gives $mK=P$. Both paired comparisons use this relation by multiplication, so they apply at $K=0$ as well.

## Four crossed cycles (section 46)

Write $(a,b,c,d,e,f)$ for the coefficients on $(0,1,9,10,11,12)$, with $b\le a$. The two principal costs give $ab<1$. The existing bounded charts prove $q>0$ when $a<1$ and when $1\le a\le 1+e+f$. In the remaining region, $0<b<1$.

Set $s=1+e+f$, $w=ef$, $V=(1+e)(1+f)$, $C=1+c$, and $u=d-b$. Fix the pairs $((0,1),(4,5))$ on the eight row and column labels. The three products of complementary rectangles are

\[
 X=P(c+d-b)-Kcd,\qquad
 Y=((1+e)u+b)((1+f)u+b),\qquad Z=C^2V .
\]

Here $K=s+b(1+a-s)-(a-s)(c+d)$ and $P=V(c+d+1)-bw-(a-s)cd$. Their discriminant is $L^2-4C^2VY$, where

\[
 L=X-Y-Z=C\bigl(u(s+2w-b)-V-b^2\bigr)-wu.
\]

If $u\ge 1/3$, set $W=2C(Vu+b)$. Then $W-L>0$, since $W-L=C((s+b)u+V+b^2+2b)+wu$. Also

\[
 W+L=C((3V-b)u-V-b^2+2b)+cwu>0.
\]

The term in parentheses is at least $b(5/3-b)>0$. The identity $VY-(Vu+b)^2=bV(e+f)u+b^2(V-1)\ge 0$ now gives a strictly negative discriminant, so genuine rank-two matching scores require $d<b+1/3$. The symmetry exchanging $c,d$ gives $c<b+1/3$.

The larger box $c,d<1+b$ has $q>0$. `PairedCycles46Box.lean` writes $c=(1+b)t$ and expands each $t^k$ in the quadratic Bernstein basis. The coefficient of $t^i(1-t)^{2-i}$ receives the factor $\binom{2-k}{i-k}$ for $i\ge k$. In each of the three tables put $a=1+e+f+\alpha$, $b=B/(a(1+B))$, and $d=(1+b)D/(1+D)$. After multiplying by the positive product $(a(1+B))^6(1+D)^2$, the resulting integer polynomial has nonnegative coefficients and constant coefficient at least one. The packed sign check verifies each table in the kernel.

## One singleton and three crossed cycles (section 38)

Write $(a,b,c,d,e,f)$ for the coefficients on $(0,1,3,8,9,11)$. Set $u=1-ab$, $T_e=u(c+e)-ace$, and $T_f=u(c+f)-bcf$. The unitary projection inequalities give $T_e,T_f>0$. At a zero of $q$ they also imply

\[
a^2+b^2+c^2-2(ab+ac+bc)<0.
\]

Thus the square roots form a triangle, and `TwoPrincipalTriangleParameters.present` gives a rational chart for $a,b,c$.

For the fixed pairs $((0,1),(5,7))$, the height relation gives the discriminant $f^2\Phi(a,b,c,e)$, where

\[
 \Phi(a,b,c,e)=\bigl(a(e-b)+b(c+e+1)-ce\bigr)^2-4ab(e-b)(c+e+1).
\]

Since $f>0$, the paired inequality gives $\Phi(a,b,c,e)\ge 0$. The principal exchange gives $\Phi(b,a,c,f)\ge 0$ using $e>0$.

Write $q=Q_0+dQ_1+d^2Q_2$, where the $Q_i$ are independent of $d$. `PairedTriangle38Signs.lean` checks that the following expressions have nonnegative coefficients on the rational triangle chart after positive denominator clearing. The first admits a constant anchor equal to one.

\[
\begin{aligned}
 &Q_0,\\
 &2Q_1-2f^2\Phi(a,b,c,e)-c^2 f T_f,\\
 &Q_2-f\Phi(a,b,c,e)-e\Phi(b,a,c,f)-c^2 T_e.
\end{aligned}
\]

Adding the terms with their nonnegative weights proves $q>0$, contradicting the signed equation. Both section proofs accept `GaleNumeratorBudget.SectionIdentity` through `budgetOn_of_identity`. Their `budgetOn` theorems use the certified section identities.

## Original entry checks

The `no_matching_of_zero` endpoints accept the normalized matching scores and the unitary cost. Both principal orders are covered. Each checked endpoint and each `budgetOn` has the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The new endpoints remove the six-axis square certificate and the Hessian root graph from the local dependency closure.

The original H2 and four-dimensional parent declarations were rechecked in source-matched modular builds. The following byte counts refer to the compact single-file rendering of each build.

| Root equation | H2 bytes before → after | Parent bytes before → after |
| --- | ---: | ---: |
| Shared square | 2,412,333 → 2,337,997 | 2,455,808 → 2,381,472 |
| Signed matching numerator | 2,418,315 → 2,549,666 | 2,461,790 → 2,593,141 |

The shared square was already present in its baseline. The signed numerator adds the general section-identity proof to its baseline while the other sections keep their existing root equations.
