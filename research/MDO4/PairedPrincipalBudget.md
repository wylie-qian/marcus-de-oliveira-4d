# Paired Plücker discriminants for the three-principal section

A complex $4\times4$ matrix of rank at most two factors as $A=LR$. Assign the eight binary vectors $P_i=L_{i,\cdot}$ and $P_{4+j}=(-R_{1j},R_{0j})$. The bracket $[i,j]=\det(P_i,P_j)$ then satisfies $[i,4+j]=A_{ij}$. In an ordered quadruple $I=(i,j,k,l)$, put $X_I=[i,j][k,l]$, $Y_I=[i,k][j,l]$, and $v_I=\operatorname{Im}(X_I\overline{Y_I})$. The determinant on the four tensor vectors $P_r\otimes\overline{P_r}$ is $-2\mathrm{i}v_I$. Thus for fixed ordered pairs $S,T$ and four other labels $a,b,c,d$, the triples

$$
u=(v_{Sab}v_{Scd},v_{Sac}v_{Sbd},v_{Sad}v_{Sbc}),\qquad
w=(v_{Tab}v_{Tcd},v_{Tac}v_{Tbd},v_{Tad}v_{Tbc})
$$

each satisfy $u_1-u_2+u_3=w_1-w_2+w_3=0$ by the three-term Plücker identity. Their coordinatewise product $r_i=u_i w_i$ has

$$
\Delta(r)=\sum_i r_i^2-2\sum_{i<j}r_i r_j=(u_1w_2-u_2w_1)^2\ge 0.
$$

Each $v_Iv_J$ with complementary $I,J$ is the reverse determinant of the two-by-two matrix of the real parts of the products $(X_I,Y_I)^{\mathsf T}(X_J,Y_J)$. The four entries are linear combinations of the twenty-four real matching scores, obtained by expanding the same-side brackets with the two-dimensional determinant identity. `PairedMatchingReference.lean` checks the expansion for $S=(0,3)$, $T=(6,7)$ and $(a,b,c,d)=(1,2,4,5)$. The balanced rational reference of section 10 gives $\Delta=-1156923/64$.

## The full section and its faces

Write $(a,b,c,d,e,f)$ for the ordinary coefficients on axes $(0,1,2,7,9,12)$, with exceptional coefficient normalized to one. Put

$$
H=1+d+e+f+de+df+ef,\quad K=H+ab+ac+bc-ae-bf-cd,\quad P=H+abc.
$$

If the real matching scores have common height $m$, the matching cubic gives $mK=P$. The preceding rectangle and its row-and-column relabeling have first coordinate $(b-S)P+SK$, where $S=1+d+e$. Their respective other coordinates are

$$
\bigl(c(a-d)(d+1),\;a(b-e)(bc+e)\bigr),\qquad
\bigl(c(b-d)(ab+d),\;a(c-e)(e+1)\bigr).
$$

Let $D(x)$ be the sum of their discriminants for $x=(a,b,c,d,e,f)$, and let $\rho x=(b,c,a,e,f,d)$. Both rectangles are valid on the cyclic relabelings as well. If $q$ is the section polynomial, the residual

$$
R(x)=2q(x)-dD(\rho x)-eD(\rho^2 x)-fD(x)
$$

must be nonpositive on real matching scores since the eliminant identity gives $q(x)=0$. The identity $mK=P$ also applies at $K=0$.

The contrary strict unitary budget projects to `PrincipalTriangleDomain.Feasible` on $(a,b,c)$. On each of its seven existing projective charts, clearing the denominator to power six gives a polynomial for $R$ with nonnegative coefficients and a positive constant. `PairedPrincipalBudget.lean` checks the residual identity and all seven signs over the integers. These signs include every boundary with zero ordinary coordinates. The resulting strict positivity of $R$ proves `PairedPrincipalBudget.budgetOn` and `budgetOn_subset`.
