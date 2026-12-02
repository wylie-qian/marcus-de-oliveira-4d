# Three principal axes and two crossed pairs

Row \(3\) has axes \((0,1,2,7,8)\). Lean checks its exact factorization
against the sparse matching polynomial. The sign-determining factor
is `threePrincipalCrossedFactor` with inputs \(a+b,ab,c,d,e\).

Place \(a+b\) on whichever of the first two principal axes has the
smaller ordinary cost. This preserves the strict budget and gives a
four-axis point with the same \(c,d,e\). The two physical
relabelings identify that face with a proved four-axis section.
The same relabeling yields the crossed-pair bound on \(c,d,e\).

The three principal-slack inequalities and these two positive factors
give strict positivity by `three_principal_crossed_pos`, including zero
coefficients on the boundary.
[Original scalar proof](HoldenPrincipalProjection.md) · [Lean bridge](FiveGraphPrincipal.lean)
