# A principal minor and five four-cycles

The paired discriminants cover the entire open orthant of six-axis row 87, whose axes are `(0,7,8,9,10,11)`. They only need the signed section factor $q$ and the rank-two matching equations. The following two tests apply to different branches of $q=0$.

Let $(a,b,c,d,e,f)$ be the section coordinates and write $q=q_0+a q_1+a^2q_2$. Set $L=d+e$, $K_0=(1+b+c)(1+d+e+f)+(d+e)f$, and $T=bf/((1+b)(1+f))$. The quadratic height invariant is $K=K_0-aL$. The exact coefficient checks give $q_1>0$, $q(1)>0$, $q(T)>0$ and $q(K_0/L)>0$, after clearing the positive denominators. Also $0<T<1<K_0/L$.

If $0<a<1$ and $q(a)=0$, then $a<T$ and $q_0\leq0$. For $q_2\geq0$, these conclusions follow from monotonicity on $a\geq0$. For $q_2<0$, concavity gives positivity on any interval where the two endpoint values are positive. Apply it on $[T,1]$ for the bound on $a$ and on $[0,1]$ if $q_0>0$. The constant coefficient has the factorization $q_0=-P_0 H$ with $P_0>0$ and $H=4bcdef-P_0$, so $H\geq0$. Also $K>0$. For the pairing $(1,2)\mid(4,5)$, let $D_\mathrm{low}$ be the discriminant after eliminating the common height. Substitute $a=Tu/(1+u)$ with $u\geq0$. The negative of the cleared discriminant minus $u^2b^3df^2(1+f)H$ has 1,081 positive coefficients, including terms with $u$ absent. This yields $D_\mathrm{low}<0$.

If $a>1$ and $q(a)=0$, then $q_2<0$ by monotonicity when $q_2\geq0$. Concavity on $[1,K_0/L]$ gives $a>K_0/L$. In particular $K<0$. For the pairing $(0,1)\mid(6,7)$, the discriminant after eliminating the height is a quadratic $D_\mathrm{high}=D_0+aD_1+a^2D_2$. Eliminate $a^2$ by writing $q_2D_\mathrm{high}-D_2 q=R_0+aR_1$. Both $R_1$ and $L R_0+K_0R_1$ have strictly positive coefficients (2,067 and 4,957 respectively). Therefore $q_2D_\mathrm{high}=R_0+aR_1>0$, so $D_\mathrm{high}<0$.

For either nonzero height invariant, the paired discriminants are computed from the real matching scores at their forced height. The Plücker sign is nonnegative for a rank-two matrix. The case $a=1$ has $q(a)>0$. Thus every signed-factor zero in the strictly positive section is excluded.

`python -B PairedRow87Cycle.py` reproduces the coefficient tests with the Python standard library. It rebuilds the quadratic and cubic height polynomials, applies the 105-coordinate matching table, and divides the cleared rectangle products by $K^2$ exactly before forming the discriminants.

`PairedPrincipalCycle.no_matching_of_zero` takes the normalized 24 scores and their signed root equation. `PairedPrincipalCycle.budgetOn` also provides the direct connection through the existing section square. The Lean coefficient checker evaluates a word at its packed point by shifting its coefficient once. The four checks passed together in 32.16 seconds with an 8,500 MB Lean limit. The real sign module took 145.22 seconds and the budget module 40.80 seconds.

The two public declarations and both reconstructed original entry types passed the axiom audit with `propext`, `Classical.choice`, and `Quot.sound`. In an isolated assembly comparison, replacing row 87 saved 32,559 bytes on each compact candidate. The H2 and parent candidates measured 2,447,760 and 2,491,235 bytes. The pinned static lint reported the 512 KiB limit for both files.
