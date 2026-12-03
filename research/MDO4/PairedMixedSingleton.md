# One singleton and five four-cycles

`PairedMixedSingleton.budgetOn` covers the six-axis section `(3,7,8,9,10,11)` (row 101 of `SixSectionData`). It combines the exact signed-factor identity with a single paired Plücker sign.

Write the six section coefficients as $(a,b,c,d,e,f)$ in this order and denote the signed factor by $q$. The matching cubic gives $mK=P_0+a(1+c)(1+e)$, with $K=(1+b+c)(1+d+e+f)+(d+e)f$. On eliminating $m$ from the pairing $(0,3)\mid(6,7)$, the three complementary products $A,B,C$ are those in `PairedMixedSingletonSigns`. They give the discriminant $\Delta=(A-B-C)^2-4BC$.

The polynomial $2q-\Delta$ has 626 positive coefficients and constant term 2. `PairedMatchingReference.nonneg_of_rank_two` gives $\Delta\geq0$ for any genuine matching score. This forces $q>0$ throughout the nonnegative coefficient orthant whenever it has a matching lift. The exact section square forces $q=0$ for the same lift.

Run `python -B PairedRow101Cap.py` to expand the direct coefficient certificate with integer arithmetic from the section table and the 105 matching coordinates. The script also verifies the earlier root-interval certificate. The Lean proof uses the packed coefficient checker for the direct certificate and combines it with the exact section square. The public budget and both original entry declarations passed the axiom audit with `propext`, `Classical.choice`, and `Quot.sound`.

An isolated assembly comparison changed only the row-101 route and used the same section-decoding and chart-remainder changes on both sides. The original entry types were checked in separate modules. The assembled candidates remain above the 512 KiB single-file limit.

The direct certificate saved another 5,776 bytes per file over the interval certificate with the paired row-88 replacement present in both versions. The new H2 and parent files measured 2,480,319 and 2,523,794 bytes. Compiling the literal sign source, checking both imported original declarations, and assembling the raw candidates took 70.89 seconds. The pinned static lint reported the size limit for both compact candidates.
