# The third mixed five-cycle support

`MixedCycleThird.budgetOn` passes the canonical support \((0,7,8,9,11,12)\). Its coordinates \((a,b,c,d,e,f)\) comprise one principal block and five four-cycles. `SpectralFiveCycles.no_rank_two_of_mixed_scaled_gap` excludes a genuine gap on this support when its quadratic invariant \(K\) is positive. [Budget proof](MixedCycleThird.lean) · [Kernel quadratic bound](SpectralFiveCycles.lean)

The matching square has root \(q=PR\), where

\[
\begin{aligned}
 P_0&=(1+b)(1+c)(1+e+f)+(1+b+c)ef,\\
 P&=P_0+d(1+b+f)(1+c+e),\\
 R&=(1+a)(P-4bcdef)+a^2dP_0.
\end{aligned}
\]

If \(K\le0\), the quadratic formula and \(d>0\) give \(a\ge1+b+c\). Then \((1+a)(b+c)\le a^2\), \(P_0\ge(b+c)ef\), and \((b+c)^2\ge4bc\) imply \(a^2 P_0\ge4(1+a)bcef\). Hence \(R>0\) and \(q>0\), which contradict the vanishing matching eliminant of a genuine gap.

The same factor $PR$ agrees over the integer polynomial ring with entry 88 of `SixSectionData.terms`. The two expressions have individual degrees at most two. Lean verifies their equality at a Kronecker point and evaluates the resulting identity at the formal variables. The two common evaluations for this row now give the original signed square for $PR$. [Factor identity and square](CompactMixedThirdSquare.lean) · [Common two-base calculation](CompactSectionRows.md)

The earlier proof verifies the signed square \(-432q^2\) by seven reduced-height integer determinants. The principal coefficient takes the values zero through six, with the other variables encoded in radix seven and base \(2^{216}\). The six-axis coefficient bound and the coefficient mass bound on \(q\) make the checks sufficient for equality over the entire integer polynomial ring. [Checked values](MixedCycleThirdValues.lean) · [Polynomial bounds and recovery](MixedCycleThirdPolynomial.lean) · [Six-axis coefficient bound](SpectralCoefficientBound.lean)
