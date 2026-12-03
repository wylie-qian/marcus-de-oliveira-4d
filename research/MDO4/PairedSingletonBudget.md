# Paired boundary for the two-singleton crossed triangle

The ordinary coefficients on axes $(0,3,4,7,9,12)$ are $(a,b,c,d,e,f)>0$. Set $D=d+1$, $F=f+1$, $G=1+a+b+c+ab+ac+bc$ and $H=a^2+b^2+c^2-2(ab+ac+bc)$. The existing projected unitary budget gives `Admissible a b c e`. The low-degree coefficient result gives $G+eH<0$ at any zero of the section polynomial $q$, so $\chi=-H>0$.

The paired rectangle with fixed pairs $(0,2)$ and $(4,7)$ and other labels $(1,3,5,6)$ yields the nonnegative quantity $(D+b)^2 p_b(F)$ on rank-two scores. This uses the height identity $mK=P$ in the matching cubic. The factor is

$$
p_b(F)=\big((a-b-c)F+c(a+b+1)\big)^2-4bcF(F-b-1).
$$

Write $L_b=(a-b-c)(a+b+1)+2b(b+1)$ and obtain $p_c,L_c$ by exchanging $b,c$. The integer identities in `PairedSingletonQuadratic.lean` give

$$
(\chi F-cL_b)^2 = 4c^2abG-\chi p_b(F),\qquad
4Gq=W(D,e,F)^2-e^2p_b(F)p_c(D),
$$

where $W=2G(D+b)(F+c)+eB$ and
$$
B=HDF+(bL_c+2G)F+(cL_b+2G)D+abc(a-b-c)-(bc+2)(1+b)(1+c)-2a(1+b+c).
$$

Suppose $p_b(F)\ge0$. Move to $F_*=(cL_b+2c\sqrt{abG})/\chi\ge F$, where $p_b(F_*)=0$. At that boundary, $W(D,e,F_*)$ has slope $2[G(e+F_*+c)-ec\sqrt{abG}]$ in $D$. The shifted CCF bound gives $e(a+b)(1+c)<(e+F_*+c)(1+a+b)$. To compare the square roots, use

$$
c\sqrt{abG}(1+a+b)\le G(a+b)(1+c).
$$

When $c\le a+b$, square $c(1+a+b)\le(a+b)(1+c)$ and use $ab\le G$. When $a+b<c$, use $(1+a+b)^2\le G$ and $ab\le (a+b)^2$. Thus the slope is positive.

At $D=1$, the midpoint is positive at $e=0$. If it were nonpositive at the given $e$, its affine dependence on $e$ would give a zero at some $0<e'\le e$. The three projected budget inequalities persist along this interval. The checked constant, linear and quadratic coefficients imply $q(a,b,c,0,e',F_*-1)>0$ by `left_face_pos`. The midpoint identity at $p_b(F_*)=0$ rules out that zero. Consequently $W(D,e,F_*)>0$ for all $D\ge1$, and $q>0$ there.

Scale $(d,f)$ by $t=(F_*-1)/f\ge1$. The radial sign theorem implies that a strictly positive value of $q$ occurs before its unique positive root. But $t=1$ was the given root. Hence $p_b(F)<0$, ruling out real heights of a complex rank-two matching on this strict unitary budget.

`budgetOn_of_section_square` accepts the integer square identity as an argument. `budgetOn` instantiates it with the existing Kronecker checks for row 63.
