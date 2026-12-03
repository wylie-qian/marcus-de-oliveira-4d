# A second principal and five-cycle section

`PairedPrincipalCrossCycles.budgetOn_of_square` proves the budget for row 88, with axes `(0,7,8,9,11,12)`, from the existing exact section square. It uses one paired matching discriminant and avoids computing a kernel plane or dividing by the quadratic height invariant.

For coefficients $(a,b,c,d,e,f)$, write $H=(1+b)(1+c)(1+e+f)+(1+b+c)ef$ and $P=H+d(1+b+f)(1+c+e)$. Six complementary rectangle volumes for the pairing $(0,1)\mid(4,5)$ give the three products

\[
 dP,\qquad bcef,\qquad
 \bigl((1+c)(1+d+e)+de\bigr)\bigl((1+b)(1+d+f)+df\bigr).
\]

The first product uses the cubic height relation $mK=P$. The discriminant of the three products is exactly $P(P-4bcdef)$. Rank at most two gives a nonnegative discriminant, hence $P-4bcdef\geq0$ because $P>0$. The existing signed factor equals $P((1+a)(P-4bcdef)+a^2dH)$. It is strictly positive when $a,d>0$, contrary to the section square on a genuine matching gap.

`python -B PairedRow88Cycle.py` independently verifies both polynomial identities from the matching table and the original signed section table, using integer arithmetic. The fixed Lean run took 34.01 seconds and checked the relabelling, the discriminant identity, and the budget against the existing signed factor.

Both original entry types and the paired budget passed the axiom audit with `propext`, `Classical.choice`, and `Quot.sound`. Replacing only row 88 in the candidate with the paired row-101 and pure-cycle proofs saved 4,462 bytes per file. The resulting H2 and parent files were 2,486,095 and 2,529,570 bytes. The pinned checker’s static lint reported the 512 KiB limit for both files.
