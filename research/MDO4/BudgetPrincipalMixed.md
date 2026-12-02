# Simultaneous triangular certificates for two principal-block pairs

Take \(g=e+xT_{2143}+yT_s\), with \(x,y\ge0\).
The cubic equation fixes the height on both slices.

| Second block \(s\) | \(K(g)/2\) | \(C(g)/6\) | Forced height |
| --- | --- | --- | --- |
| Singleton \(1423\) | \(1\) | \(1+y\) | \(1+y\) |
| Crossed pair \(3142\) | \(1+y\) | \(1+y\) | \(1\) |

At the forced height the Hessian equals \(H(u)+xH(v)+yH(w)\).
Each slice has fixed integral matrices \(L,R\) for which the three
matrices \(LH(u)R,LH(v)R,LH(w)R\) are upper triangular. The diagonal
of the first is strictly positive, and those of the other two are
nonnegative. Hence \(LH(m\mathbf1-g)R\) has positive determinant.
Every genuine rank-two score has singular Hessian at its height, so
these slices and their boundary supports pass the unitary budget.
The coordinate equalities, triangular entries and conclusion are
checked in the kernel. [Integer flags](MixedPairFlags.lean) · [Actual unitary budgets](BudgetPrincipalMixed.lean) · [Normalized spectral equations](OrdinaryPairBudget.lean)
