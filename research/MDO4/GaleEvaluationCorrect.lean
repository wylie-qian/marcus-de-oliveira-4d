import MDO4.GaleSectionValue
import MDO4.GaleIndexedGap
import MDO4.GaleCubicSum
import MDO4.GaleIntegralHeight

/-! The integer section evaluator computes the geometric quartic and its exact scaling. -/
namespace OMA.MDO4.GaleEvaluationCorrect

open scoped BigOperators
open GaleSectionValue GaleIndexedGap SpectralCubic
open GaleIndexedQuartic (cells termSign termIndices rectangleValues indexedQuartic)
open GaleMatchingCoordinates (extend)
open GaleCubicSum (matchingSign cubic_eq_signed_matching quadratic_eq_signed_matching)
open SpectralMatching (basisIndex)
open BlockGapCoordinates (exceptionalInt ordinaryInt)

private def baseVector (j : Fin 14) : ℤ := exceptionalInt (basisIndex j)
private def axisVector (a : Fin 13) (j : Fin 14) : ℤ := ordinaryInt a (basisIndex j)

private theorem rows_size : cachedRows.size = 105 := by decide +kernel
private theorem cells_size : cachedCells.size = 35 := by decide +kernel
private theorem splits_size : cachedSplits.size = 48 := by decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 30000000 in
private theorem row_header (m : Fin 105) :
    rowBase cachedRows[m.val]! = extend baseVector m ∧
    rowHeight cachedRows[m.val]! = extend (ones : Fin 14 → ℤ) m ∧
    rowSign cachedRows[m.val]! = matchingSign m := by
  revert m
  decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 60000000 in
private theorem row_axis (m : Fin 105) (a : Fin 13) :
    (rowAxes cachedRows[m.val]!)[a.val]! = extend (axisVector a) m := by
  revert a
  fin_cases m <;> decide +kernel

/-- The stored coefficient of a physical ordinary block is its actual matching coordinate. -/
theorem ordinary_matching (a : Fin 13) (m : Fin 105) :
    (rowAxes cachedRows[m.val]!)[a.val]! = extend (fun j => ordinaryInt a (basisIndex j)) m :=
  row_axis m a

private theorem cached_cell (j : Fin 35) (i : Fin 4) :
    (cachedCells[j.val]!)[i.val]! = (cells j i).val := by
  revert j i
  decide +kernel

private theorem cached_split_sign (r : Fin 48) : cachedSplits[r.val]!.1 = termSign r := by
  revert r
  decide +kernel

private theorem cached_split_index (r : Fin 48) (i : Fin 6) :
    cachedSplits[r.val]!.2[i.val]! = (termIndices r i).val := by
  revert r i
  decide +kernel

private theorem list_foldl_sum (l : List α) (f : α → ℤ) (z : ℤ) :
    l.foldl (fun a t => a + f t) z = z + (l.map f).sum := by
  induction l generalizing z with
  | nil => simp
  | cons a l ih => simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons, add_assoc]

private theorem finRange_fold {n : ℕ} (f : Fin n → ℤ) (z : ℤ) :
    (List.finRange n).foldl (fun a i => a + f i) z = z + ∑ i, f i := by
  rw [list_foldl_sum]
  simp only [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]

private theorem array_fold {α : Type*} [Inhabited α] (l : Array α) {n : ℕ}
    (hl : l.size = n) (f : α → ℤ) :
    l.foldl (fun a t => a + f t) 0 = ∑ i : Fin n, f l[i.val]! := by
  subst n
  rw [← Array.foldl_toList, list_foldl_sum, zero_add, ← List.ofFn_getElem_eq_map, List.sum_ofFn]
  exact Finset.sum_congr rfl fun i _ => by rw [getElem!_pos l i.val i.isLt, Array.getElem_toList]

private theorem array_map_get {α β : Type*} [Inhabited α] [Inhabited β]
    (l : Array α) (f : α → β) {i : ℕ} (hi : i < l.size) :
    (l.map f)[i]! = f l[i]! := by
  have hmap : i < (l.map f).size := by simpa only [Array.size_map] using hi
  rw [getElem!_pos (l.map f) i hmap, getElem!_pos l i hi, Array.getElem_map]

private theorem array_zip_get {α β : Type*} [Inhabited α] [Inhabited β]
    (a : Array α) (b : Array β) {i : ℕ} (ha : i < a.size) (hb : i < b.size) :
    (a.zip b)[i]! = (a[i]!,b[i]!) := by
  have hzip : i < (a.zip b).size := by rw [Array.size_zip]; omega
  rw [getElem!_pos (a.zip b) i hzip, Array.getElem_zip, getElem!_pos a i ha, getElem!_pos b i hb]

private def extendLinear (m : Fin 105) : (Fin 14 → ℤ) →ₗ[ℤ] ℤ where
  toFun x := extend x m
  map_add' x y := by simp only [extend, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [extend, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

private theorem extend_gap {s : ℕ} (axes : Fin s → Fin 13) (x : Fin s → ℤ) (m : Fin 105) :
    extend (gap axes x) m = extend baseVector m + ∑ i, x i * extend (axisVector (axes i)) m := by
  have hg : gap axes x = baseVector + ∑ i, x i • axisVector (axes i) := by
    funext j
    simp only [gap, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, baseVector, axisVector]
  change extendLinear m (gap axes x) = extendLinear m baseVector +
    ∑ i, x i * extendLinear m (axisVector (axes i))
  simp only [hg, map_add, map_sum, map_smul, smul_eq_mul]

private theorem extend_height (g : Fin 14 → ℤ) (h k : ℤ) (m : Fin 105) :
    extend (fun j => h - k * g j) m = h * extend ones m - k * extend g m := by
  have hy : (fun j => h - k * g j) = h • (ones : Fin 14 → ℤ) - k • g := by
    funext j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ones, mul_one]
  rw [hy]
  change extendLinear m (h • ones - k • g) = h * extendLinear m ones - k * extendLinear m g
  simp only [map_sub, map_smul, smul_eq_mul]

private def rowGaps {s : ℕ} (axes : Fin s → Fin 13) (x : Fin s → ℤ) : Array ℤ :=
  cachedRows.map fun r => (List.finRange s).foldl
    (fun a i => a + x i * (rowAxes r)[(axes i).val]!) (rowBase r)

private theorem rowGaps_size {s : ℕ} (axes : Fin s → Fin 13) (x : Fin s → ℤ) :
    (rowGaps axes x).size = 105 := by rw [rowGaps, Array.size_map, rows_size]

private theorem rowGaps_get {s : ℕ} (axes : Fin s → Fin 13) (x : Fin s → ℤ) (m : Fin 105) :
    (rowGaps axes x)[m.val]! = extend (gap axes x) m := by
  have hm : m.val < cachedRows.size := by rw [rows_size]; exact m.isLt
  unfold rowGaps
  rw [array_map_get _ _ hm, finRange_fold, extend_gap, (row_header m).1]
  simp only [row_axis]

private def moments (l : Array (Row × ℤ)) : ℤ × ℤ :=
  (l.foldl (fun a v => a + rowSign v.1 * rowHeight v.1 * v.2^2) 0,
   l.foldl (fun a v => a + rowSign v.1 * v.2^3) 0)

private theorem moments_eq (l : Array (Row × ℤ)) (hl : l.size = 105) (g : Fin 14 → ℤ)
    (h : ∀ m : Fin 105, l[m.val]! = (cachedRows[m.val]!, extend g m)) :
    moments l = (quadratic g, cubic g) := by
  apply Prod.ext
  · change l.foldl (fun a v => a + rowSign v.1 * rowHeight v.1 * v.2^2) 0 = quadratic g
    rw [array_fold _ hl, quadratic_eq_signed_matching]
    simp only [h, (row_header _).2.1, (row_header _).2.2, Int.cast_id]
  · change l.foldl (fun a v => a + rowSign v.1 * v.2^3) 0 = cubic g
    rw [array_fold _ hl, cubic_eq_signed_matching]
    simp only [h, (row_header _).2.2, Int.cast_id]

private theorem cached_rectangle (scores : Array ℤ) (y : Fin 14 → ℤ)
    (hs : ∀ m : Fin 105, scores[m.val]! = extend y m) (j : Fin 35) :
    evalRectangle scores cachedCells[j.val]! = rectangleValues y j := by
  have hc (i : Fin 4) : scores[(cachedCells[j.val]!)[i.val]!]! = extend y (cells j i) := by
    rw [cached_cell]
    exact hs (cells j i)
  exact congrArg₂ (· - ·) (congrArg₂ (· * ·) (hc 1) (hc 2)) (congrArg₂ (· * ·) (hc 0) (hc 3))

private def indexedTerm (v : Fin 35 → ℤ) (r : Fin 48) : ℤ :=
  let x := v (termIndices r 0) * v (termIndices r 1)
  let y := v (termIndices r 2) * v (termIndices r 3)
  let z := v (termIndices r 4) * v (termIndices r 5)
  termSign r * ((x-y-z)^2 - 4*y*z)

private theorem cached_term (rect : Array ℤ) (v : Fin 35 → ℤ)
    (hv : ∀ j : Fin 35, rect[j.val]! = v j) (r : Fin 48) :
    evalSignedTerm rect cachedSplits[r.val]! = indexedTerm v r := by
  have ht (i : Fin 6) : rect[cachedSplits[r.val]!.2[i.val]!]! = v (termIndices r i) := by
    rw [cached_split_index]
    exact hv (termIndices r i)
  let t (i : Fin 6) := rect[cachedSplits[r.val]!.2[i.val]!]!
  change cachedSplits[r.val]!.1 *
    ((t 0*t 1 - t 2*t 3 - t 4*t 5)^2 - 4*(t 2*t 3)*(t 4*t 5)) = indexedTerm v r
  simp only [t, ht, cached_split_sign, indexedTerm]

private def numerator (scores : Array ℤ) : ℤ :=
  let rectangles := cachedCells.map (evalRectangle scores)
  cachedSplits.foldl (fun a t => a + evalSignedTerm rectangles t) 0

private theorem numerator_eq (scores : Array ℤ) (y : Fin 14 → ℤ)
    (hscore : ∀ m : Fin 105, scores[m.val]! = extend y m) : numerator scores = indexedQuartic y := by
  let rect := cachedCells.map (evalRectangle scores)
  have hr (j : Fin 35) : rect[j.val]! = rectangleValues y j := by
    change (cachedCells.map (evalRectangle scores))[j.val]! = _
    have hj : j.val < cachedCells.size := by rw [cells_size]; exact j.isLt
    rw [array_map_get _ _ hj, cached_rectangle _ _ hscore]
  change cachedSplits.foldl (fun a t => a + evalSignedTerm rect t) 0 =
    ∑ r, indexedTerm (rectangleValues y) r
  rw [array_fold _ splits_size]
  exact Finset.sum_congr rfl fun r _ => cached_term rect (rectangleValues y) hr r

/-- The evaluator agrees with the original invariants and indexed quartic for every integer section. -/
theorem scaledEvaluation_eq {s : ℕ} (axes : Fin s → Fin 13) (x : Fin s → ℤ) :
    scaledEvaluation axes x =
      let g := gap axes x
      let k := quadratic g / 2
      let h := cubic g / 6
      let y := fun j => h - k * g j
      (indexedQuartic y, 12 * k^6 * extend y 2) := by
  let g := gap axes x
  let r := cachedRows.zip (rowGaps axes x)
  have hsize : r.size = 105 := by
    change (cachedRows.zip (rowGaps axes x)).size = 105
    simp only [Array.size_zip, rows_size, rowGaps_size, min_self]
  have hrows (m : Fin 105) : r[m.val]! = (cachedRows[m.val]!, extend g m) := by
    have hm : m.val < cachedRows.size := by rw [rows_size]; exact m.isLt
    have hgm : m.val < (rowGaps axes x).size := by rw [rowGaps_size]; exact m.isLt
    change (cachedRows.zip (rowGaps axes x))[m.val]! = _
    rw [array_zip_get _ _ hm hgm, rowGaps_get]
  let k := (moments r).1 / 2
  let h := (moments r).2 / 6
  let y := fun j => h - k * g j
  let scores := r.map fun v => h * rowHeight v.1 - k * v.2
  have hscore (m : Fin 105) : scores[m.val]! = extend y m := by
    have hm : m.val < r.size := by rw [hsize]; exact m.isLt
    change (r.map fun v => h * rowHeight v.1 - k * v.2)[m.val]! = _
    rw [array_map_get _ _ hm, hrows, extend_height, (row_header m).2.1]
  change (numerator scores, (12 : ℤ) * k^6 * scores[2]!) = _
  have h2 : scores[2]! = extend y 2 := hscore 2
  rw [numerator_eq scores y hscore, h2]
  simp only [y, h, k, moments_eq r hsize g hrows, g]

/-- A cross-product certificate for the fast evaluator is one for the geometric formula. -/
theorem exactValue_of_cross {s : ℕ} (axes : Fin s → Fin 13) (x : Fin s → ℤ) (v : ℤ)
    (hd : (scaledEvaluation axes x).2 ≠ 0)
    (hn : (scaledEvaluation axes x).1 = (scaledEvaluation axes x).2 * v) :
    ExactValue (gap axes x) v := by
  rw [scaledEvaluation_eq] at hd hn
  obtain ⟨hk,hh⟩ := GaleIntegralHeight.exact_heights (gap axes x)
  exact ⟨hk, hh, hd, hn⟩

end OMA.MDO4.GaleEvaluationCorrect
