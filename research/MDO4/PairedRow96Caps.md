# One paired sign on the three-singleton budget

On row 96 with axes `(3,4,5,8,9,11)`, let $(a,b,c)$ be the singleton coefficients and $(d,e,f)$ the other three coefficients. A strict unitary budget gives the CCF inequalities

\[
(1+b)(1+c)+d(1-bc)>0,\quad
(1+a)(1+b)+e(1-ab)>0,\quad
(1+a)(1+c)+f(1-ac)>0.
\]

These are the inequalities in `SixRow96Scalar.caps_of_budget`. Simultaneous relabellings of the singleton and crossed coefficients permit $a\geq b\geq c$.

Set $A=a/(1+a)$, $B=b/(1+b)$, and $C=c/(1+c)$. The inequality for $d$ becomes $1+d(1-B-C)>0$, and the other two use $A+B$ and $A+C$. Since $A+B\geq A+C\geq B+C$, the three planes where a sum equals one split the ordered simplex into four tetrahedra. Their vertices are in `PairedRow96Caps.py`, in the order used by these barycentric coordinates.

| Region | Barycentric coordinates |
|---|---|
| $A+B\leq1$ | $1-A-B,\ A-B,\ 2(B-C),\ 2C$ |
| $A+B\geq1\geq A+C$ | $A-B,\ A+B-1,\ 2(1-A-C),\ 2C$ |
| $A+C\geq1\geq B+C$ | $1-B-C,\ B-C,\ 2(A+C-1),\ 2(1-A)$ |
| $B+C\geq1$ | $B-C,\ B+C-1,\ 2(A-B),\ 2(1-A)$ |

For nonnegative homogeneous weights $\lambda$, let $S=2\sum_i\lambda_i$ and let $N_A,N_B,N_C$ be the weighted coordinates of the doubled vertices. Use ratios $a=N_A/(S-N_A)$ and the corresponding ratios for $b,c$. For a crossed coefficient with active cap, set $L$ to the sum of its two numerator coordinates. The ratio $S t/[L+(L-S)t]$, with $t\geq0$, covers the full capped interval. In fact, $t=Ld/[S+(S-L)d]$ for the coefficient $d$. For an inactive cap, use $d=t$. The two ratios agree on $L=S$.

Use the paired discriminant $\Delta$ for the label pair $(1,3)\mid(4,7)$ in the original binary points. The verifier reconstructs $\Delta$ from the 105 matching coordinates and the cubic height relation, clearing and exactly cancelling $K^2$ from the complementary rectangle products. Here $K=1+d+e+f+de+df+ef>0$. The sign $\Delta\geq0$ holds for every real score of a complex matrix of rank at most two.

Let $q$ be the exact signed section factor. Substitution into $4q-\Delta$, with denominator powers $(3,3,3,2,2,2)$, gives 5,660, 9,294, 14,658, and 21,851 positive coefficients on the four charts. At $d=e=f=0$, the original difference is $4((1+a)(1+b)(1+c))^3$. After clearing denominators, this gives the strict anchor $4S^9\prod_{\mathrm{active}} L^2$ for every chart, including shared faces. Therefore $4q-\Delta>0$ on the true CCF domain, and $\Delta\geq0$ forces $q>0$. The section equation on a genuine matching score forces $q=0$.

Run `python -B PairedRow96Caps.py` to verify the comparison using the standard library. Each crossed coefficient has degree at most two. The checker evaluates its 27 coefficient slices separately. Within each slice, the simplex weights have a known homogeneous degree. Setting the first weight to one preserves coefficient labels, and a mixed-radix integer digit mask checks every coefficient without carries.

The Lean checker collects each of the 27 crossed-exponent groups before multiplying by its crossed factors. `Paired96Grouped.evaluate_eq` proves that this evaluation agrees with the original Laurent expression. The four packed masks prove coefficient nonnegativity, so the gauge polynomial is monotone on the nonnegative orthant. Homogeneity and continuity extend the comparison to all four-weight vectors, including the face where the first weight is zero.

`Paired96Certified.no_matching_of_root` derives the contradiction from a root equation for genuine normalized matching scores. The section square supplies that equation through `SectionBudget.evaluate_zero_of_matching`. The alternative `Paired96Certified.budgetOn` takes the signed-numerator identity and covers every support contained in the six axes.

In the fixed Lean 4.33.1 environment, the four packed tests finished in 40.65 seconds. The square-based substitution passed the type and axiom audits for both original entry points. With the rest of the proof and assembler held fixed, the compact remaining H2 file fell from 2,362,045 to 2,250,598 bytes, and the parent file fell from 2,405,520 to 2,294,073 bytes. The official static checker reported the 512 KiB size limit for both files.

The integrated H2 uses the same section-96 proof with the shared arithmetic decoder and the section-88 and section-101 boundary arguments. This takes 2,203,480 bytes for H2 and 2,246,955 for its four-dimensional parent. Each saves 112,355 bytes over the preceding integrated source. The new H2 SHA-256 is `ef6b82e2f50e1a7f4981bc57c13ab9f63d9b067c27c303e3f42ea8dbb03e5370`. The parent SHA-256 is `826cbd53599e454c12a40db59cd8b88b32abec79024f7bd2ac6e816ca689687a`. Their dependency inventories contain 11,364 constants across 456 modules and 11,415 across 459 respectively. Both modular original statements passed their exact-type checks with `propext`, `Classical.choice` and `Quot.sound`. The registry checker at `5e4a62190f81` stopped both standalone sources at the size limit before running Lean. [Original section dispatch](SixVerifiedBudgets.lean) · [Paired exclusion](Paired96Certified.lean)
