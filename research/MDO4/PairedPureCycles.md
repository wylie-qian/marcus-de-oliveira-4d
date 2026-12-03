# A paired Plücker test for pure four-cycle gaps

A canonical gap with at least five positive coefficients among the six four-cycle axes $7,\ldots,12$, and with zero coefficients on the other axes, has no complex rank-two matching lift. This includes all six five-axis faces. [Lean proof](PairedPureCycles.lean)

Write $(a,b,c,d,e,f)$ for the coefficients in axis order. Use fixed pairs $(0,1)$, $(4,6)$ and the remaining labels $(2,3,5,7)$ in the paired Plücker discriminant. The proof reuses the existing twenty-four-score expansion after relabeling rows by $(0,2,3,1)$ and columns by $(1,3,0,2)$. Its three complementary products in this orientation are $A,B,C$. The cubic gives $mK=P$ for a matching score of height $m$.

Put $s=1+c+e$, $t=ce$, $r=d+f$, $w=df$, $G=bs+t$, and $L=br+w$. The exact score expansion and height relation give

$$
B=(L+d)(L+f),\qquad C=G(G+s),\qquad A-B-C=2(GL+bsr-2tw).
$$

The discriminant is minus four times

$$
(L^2+rL+w)(G^2+sG)-(GL+bsr-2tw)^2.
$$

Expansion in $b,s,t,r,w$ gives 18 positive terms. Among them are $bs^2w$, $stw$, and $bstr^2$. The first term is positive when $b,d,f>0$. If $b=0$, the second term is positive when $c,d,e,f>0$. If $d=0$ or $f=0$, the third term is positive when $b,c,e>0$ and the other crossed coefficient is positive. With at most one zero, one of these cases applies. The paired Plücker inequality requires a nonnegative discriminant for every rank-two lift.

The `GalePairedExclusion` module proves the same necessary inequality for any covering relabeling, including a nonnegative weighted sum of such tests. It uses the denominator-free scores $P\mathbf{1}-Kg$ for a normalized real gap $g$. Homogeneity gives the factor $K^8\ge0$ and includes the case $K=0$. [General Lean interface](GalePairedExclusion.lean)

## Other spectral sections

The exact reference tests enumerate the 210 unordered pairs of disjoint fixed pairs, including the 48 used in the alternating quartic. Changing the order inside a pair changes the orientation of each corresponding volume and cancels in the paired product. Permuting the four remaining labels permutes the three products, so the 210 tests cover every labeling. The uniform row-102 reference gives $\Delta=-768$ for the selected pairing.

| Row | Positive section root | Forced height | Paired tests | Failure of a necessary strict-budget bound |
| --- | --- | ---: | --- | --- |
| 63 | $(1,3,3,2,9,2)$ | $9/5$ | 197 positive, 13 zero | Merged bound has value $-39$, shifted bound has value $-79$ |
| 96 | $(1,3,3,41/5,1,1)$ | $369/143$ | 198 positive, 12 zero | The two-singleton cap has value $-248/5$ |

These zeros pass the signed section equation and all 210 paired inequalities in the full positive chambers of rows 63 and 96. The row-96 point has an exact complex rank-two lift. [Exact sign checks](PairedSpectralChecks.py) · [Row-96 rank-two reconstruction](HoldenThreeSingletonWitness.py)

Row 96 has a direct exclusion when all three singleton coefficients lie in $[0,1]$. In order $d,e,f$, use fixed pairs $((0,1),(5,7))$, $((0,2),(4,7))$, and $((1,2),(6,7))$, with unscaled discriminants $\Delta_d,\Delta_e,\Delta_f$. The fifth crossed degree cancels in $R=q-d\Delta_d-e\Delta_e-f\Delta_f$. Substituting $x/(1+x)$ in the three singleton coordinates and clearing denominators gives 2,863 positive coefficients. The homogenized coefficient check extends nonnegativity of each crossed-degree part to singleton coordinates equal to one. The crossed-degree-zero coefficient is $(1+a)^3(1+b)^3(1+c)^3>0$, giving strict positivity at these boundaries. Since each discriminant is nonnegative at a lift, $R>0$ contradicts $q=0$. The proof on this bounded region is checked by standard-library integer arithmetic. [Bounded row-96 checker](PairedRow96Box.py)

## Original entry comparison

Replacing the original row-102 dispatch in an isolated `MDO4FiberEntryBuild` copy preserves both original types and the permitted axioms `propext`, `Classical.choice`, and `Quot.sound`. The H2 dependency count decreases from 12,255 to 12,204, and the parent count decreases from 12,306 to 12,255. The comparison removes 87 old constants and adds 36, with 21,118 bytes of source ranges exclusive to the old pure-cycle route.

The same standalone assembler saves 12,435 bytes in each candidate. Applying the existing Gale section and chart transformations to both versions gives 2,506,413 bytes for H2 and 2,549,888 bytes for its parent. The modular type and axiom checks cover the reconstructed entries. The unchanged public checker at `11e72b0b3f3c` reports only the 512 KiB source-size error.

```sh
python -EsB research/MDO4/PairedSpectralChecks.py
python -EsB research/MDO4/PairedRow96Box.py
```
