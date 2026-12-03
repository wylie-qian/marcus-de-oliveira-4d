import MDO4.CompactRow4Anchor

/-! Exact reflected witnesses for the three row 4 chambers. -/
namespace OMA.MDO4.CompactRow4Data

open SectionExpression (Expr)
open SectionPolynomial (Term value)
open CompactRow4Core (Certificate parameter residual)
open CompactRow4Costs (Chamber Factor factor raw)
open CompactRow4Projection (Budget Facts)
open CompactRow4Polynomial (coefficients)
open FiveChamberCertificate (constant constant_value coordinate coordinate_value)
open UnitIntervalCone (transform)

private abbrev size : Chamber → ℕ
  | .small => 18
  | .otherLarge => 14
  | .pivotLarge => 35

private def generators : (r : Chamber) → Fin (size r) → Factor × Option Factor
  | .small => ![(.smallCap, none), (.slack, none), (.joint, none), (.joint, some .smallProduct), (.joint, some .mix), (.smallProduct, none), (.smallProduct, some .smallCap), (.mix, none), (.mix, some .smallCap), (.mix, some .slack), (.mix, some .smallProduct), (.mix, some .mix), (.mix, some .smallSum), (.pair, some .smallProduct), (.starSum, none), (.starSum, some .smallProduct), (.smallSum, none), (.smallSum, some .smallProduct)]
  | .otherLarge => ![(.largePair, none), (.slack, none), (.joint, none), (.joint, some .largeSum), (.joint, some .mix), (.largeSum, some .largePair), (.mix, none), (.mix, some .mix), (.mix, some .pair), (.mix, some .starSum), (.mix, some .largeProduct), (.pair, none), (.starSum, none), (.largeProduct, none)]
  | .pivotLarge => ![(.crossed, some .discriminant), (.crossed, some .tightProduct), (.slack, none), (.joint, none), (.joint, some .starSum), (.mix, some .slack), (.mix, some .discriminant), (.mix, some .starSum), (.mix, some .tightProduct), (.mix, some .tightSum), (.sumCap, some .tightSum), (.shifted, some .discriminant), (.shifted, some .mix), (.shifted, some .starSum), (.shifted, some .tightSum), (.shiftedSpectral, none), (.shiftedSpectral, some .mix), (.shiftedSpectral, some .productCap), (.shiftedSpectral, some .sumCap), (.shiftedSpectral, some .starProduct), (.shiftedSpectral, some .starSum), (.spectral, none), (.spectral, some .slack), (.spectral, some .discriminant), (.spectral, some .mix), (.spectral, some .productGap), (.spectral, some .starSum), (.spectral, some .tightSum), (.starSum, none), (.starSum, some .starSum), (.starSum, some .tightProduct), (.starSum, some .tightSum), (.tightProduct, none), (.tightSum, none), (.tightSum, some .productGap)]

private def c : (r : Chamber) → Certificate (size r)
  | .small => ⟨4,3,[(0,[2596, 1706, 1625]),
    (1,[2920]),
    (2,[3024, 3267, 2970, 3213, 1731, 3025, 2971, 3214, 7294, 2947]),
    (3,[730]),
    (4,[2916, 1701, 1539]),
    (5,[734]),
    (6,[1540, 1487]),
    (7,[2920, 4405]),
    (8,[1863]),
    (9,[1701]),
    (10,[1459]),
    (11,[756]),
    (12,[1539]),
    (13,[1782]),
    (14,[1467, 981, 3006, 1062, 900, 1872, 3681, 2466, 3033, 3276, 1521, 1764, 1461, 2433, 3729, 5430, 2352, 2595, 2946, 3918, 3027, 3999, 1515, 1758, 1711, 1792, 1630, 3196, 1576, 1819, 1522, 1765, 1705, 1543, 2515, 1624, 2218, 3919, 4486, 2542, 2245, 3217]),
    (15,[972, 1782, 891, 999, 730]),
    (16,[1468, 1462, 1705, 5188, 2515, 1624, 4405, 3919, 3028, 1084, 1516]),
    (17,[757])]⟩
  | .otherLarge => ⟨2,3,[(0,[3330, 1704, 3000, 3243, 1623, 1866, 1731, 1462, 976, 4459, 7321]),
    (1,[759]),
    (2,[1566, 1809, 1512, 1755, 759, 1567, 1513, 1756, 1462, 1489]),
    (3,[999]),
    (4,[2916]),
    (5,[1458, 892]),
    (6,[2920]),
    (7,[1458]),
    (8,[1863]),
    (9,[972, 1782, 891]),
    (10,[756]),
    (11,[1867]),
    (12,[1467, 1710, 1548, 3249, 1629, 2223, 1008, 1575, 1818, 792, 1035, 1488, 1731, 2298, 2541, 786, 1029, 982, 901, 1738, 847, 1090, 793, 1036, 1705, 1543, 3973, 1624, 3190, 3028, 1813, 1516, 1759]),
    (13,[1737])]⟩
  | .pivotLarge => ⟨12,5,[(0,[15750]),
    (1,[31881]),
    (2,[250005, 500015, 500006, 1250016, 187507, 1000017, 250018]),
    (3,[378255, 188255, 187755, 593760, 78140]),
    (4,[203136]),
    (5,[112630]),
    (6,[63250]),
    (7,[128255]),
    (8,[34380, 15756, 19382, 32507]),
    (9,[34376, 19376, 16876, 20001, 31877, 31377]),
    (10,[110014]),
    (11,[31250, 31251]),
    (12,[47505]),
    (13,[94380]),
    (14,[31255, 15755, 15631]),
    (15,[110025, 187650, 437505, 718880, 94505, 187755, 171890, 468766, 78762, 359392]),
    (16,[62525, 265630, 63130, 93880]),
    (17,[15655]),
    (18,[15630]),
    (19,[62505]),
    (20,[31380, 62526]),
    (21,[125775, 375630, 157005, 187755, 468881, 266381, 375256, 140642, 187518]),
    (22,[31255, 500006]),
    (23,[93756]),
    (24,[31880, 172005, 62506, 94381]),
    (25,[62507]),
    (26,[31275, 47005, 172506, 265756]),
    (27,[15635]),
    (28,[125130]),
    (29,[34380, 65755]),
    (30,[34381, 31381, 16882]),
    (31,[34376, 19376, 16876, 19501, 18752]),
    (32,[50025, 50650, 48150, 97025, 50775, 47150, 50275, 18755, 65755, 97130]),
    (33,[50630, 48130, 35627]),
    (34,[47500])]⟩

private def box : Chamber → Fin 6 → ℕ
  | .small => ![2, 2, 2, 3, 2, 1]
  | .otherLarge => ![2, 2, 2, 3, 2, 1]
  | .pivotLarge => ![6, 5, 2, 3, 2, 1]

set_option maxRecDepth 36000
set_option maxHeartbeats 0

private def cost (r : Chamber) (k : Factor) : Expr 6 :=
  transform r.upper 0 (CompactCoefficientExpressions.terms (factor r k))

private def generator (r : Chamber) (j : Fin (size r)) : Expr 6 :=
  match (generators r j).2 with
  | none => cost r (generators r j).1
  | some k => .mul (cost r (generators r j).1) (cost r k)

private def target (r : Chamber) : Expr 6 := transform r.upper 0 coefficients

private def anchor : Chamber → Expr 6
  | .pivotLarge => FiveChamberUnitInterval.translated 0 CompactRow4Anchor.high
  | r => .mul (.add (constant 1) (coordinate 0)) (cost r .mix)

private theorem checked (r : Chamber) : SectionExpression.checkNonnegativeAt (box r) 30
    (residual (c r) (target r) (anchor r) (generator r)) = true := by
  cases r <;> decide +kernel

private theorem cost_nonneg (r : Chamber) (x : Fin 6 → ℝ)
    (hx : ∀ j, 0 ≤ x j) (h : Facts x) (hr : r.admits x)
    (k : Factor) : 0 ≤ (cost r k).value (parameter r.upper 0 (raw x)) := by
  obtain ⟨v,hv,he⟩ := CompactRow4Core.chart_value r.upper 0 (raw x)
    (CompactRow4Costs.raw_nonneg hx) (r.interval x hr) (CompactCoefficientExpressions.terms (factor r k))
  rw [cost,he,CompactCoefficientExpressions.value_terms]
  exact mul_nonneg hv.le (CompactRow4Costs.factor_nonneg x hx h r hr k)

private theorem generator_nonneg (r : Chamber) (x : Fin 6 → ℝ)
    (hx : ∀ j, 0 ≤ x j) (h : Facts x) (hr : r.admits x)
    (j : Fin (size r)) : 0 ≤ (generator r j).value (parameter r.upper 0 (raw x)) := by
  unfold generator
  split
  · exact cost_nonneg r x hx h hr _
  · exact mul_nonneg (cost_nonneg r x hx h hr _) (cost_nonneg r x hx h hr _)

private theorem mix_cost_pos (r : Chamber) (x : Fin 6 → ℝ) (hx : ∀ j, 0 ≤ x j) (hr : r.admits x)
    (h : Facts x) :
    0 < (.mul (.add (constant 1) (coordinate 0)) (cost r .mix) : Expr 6).value
      (parameter r.upper 0 (raw x)) := by
  obtain ⟨v,hv,he⟩ := CompactRow4Core.chart_value r.upper 0 (raw x) (CompactRow4Costs.raw_nonneg hx)
    (r.interval x hr) (CompactCoefficientExpressions.terms (factor r .mix))
  simp only [Expr.value,constant_value,coordinate_value,Int.cast_one,cost,he,CompactCoefficientExpressions.value_terms]
  exact mul_pos (add_pos_of_pos_of_nonneg zero_lt_one
    (CompactRow4Core.parameter_nonneg r.upper 0 (raw x) (CompactRow4Costs.raw_nonneg hx) (r.interval x hr) 0))
    (mul_pos hv (CompactRow4Costs.mix_pos r x h))

theorem value_pos (r : Chamber) (U : SpectralOrbit.Unitary4) (x : Fin 6 → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hb : Budget U x) (hr : r.admits x) : 0 < value (raw x) coefficients := by
  have h := CompactRow4Projection.facts U x hx hb
  have ha : 0 < (anchor r).value (parameter r.upper 0 (raw x)) := by
    cases r
    · exact mix_cost_pos .small x hx hr h
    · exact mix_cost_pos .otherLarge x hx hr h
    · rw [anchor,Chamber.upper,show parameter true 0 (raw x) = Function.update (raw x) 0 ((raw x) 0-1) by
        simp [parameter],FiveChamberUnitInterval.translated_value]
      exact CompactRow4Anchor.high_pos x hx h
  have hn := CompactRow4Costs.raw_nonneg hx
  have hz := CompactRow4Core.parameter_nonneg r.upper 0 (raw x) hn (r.interval x hr)
  have hm : 0 < (c r).scale := by cases r <;> decide
  have ht := CompactRow4Core.positive (c r) (target r) (anchor r) (generator r)
    hm (box r) 30 (checked r) _ hz ha (generator_nonneg r x hx h hr)
  obtain ⟨v,hv,he⟩ := CompactRow4Core.chart_value r.upper 0 (raw x) hn (r.interval x hr) coefficients
  rw [target,he] at ht
  exact (mul_pos_iff_of_pos_left hv).mp ht

end OMA.MDO4.CompactRow4Data
