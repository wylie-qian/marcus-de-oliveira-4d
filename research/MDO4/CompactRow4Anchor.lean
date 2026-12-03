import MDO4.CompactRow4Costs
import MDO4.CompactRow4Polynomial
import MDO4.LaurentSection

/-! The high-pivot anchor clears only the three enlarged nonprincipal arguments. -/
namespace OMA.MDO4.CompactRow4Anchor

open scoped BigOperators
open SectionExpression (Expr)
open SectionPolynomial (Term value)
open FiveChamberCertificate (constant constant_value coordinate coordinate_value)
open LaurentSection (Chart Represents scalarProduct)
open CompactRow4Polynomial (boundary)
open CompactRow4Projection (Facts)
open CompactRow4Costs (raw slack slack_value)

private def exponentAt (i : Fin 7) (D : ℕ) (j : Fin 7) : ℕ := if i=j then D else 0

private def chart : Chart 6 6 7 := ⟨
  Fin.snoc (fun i => coordinate i) slack,
  fun i => exponentAt i.castSucc 1,
  fun i => exponentAt 6 (if 3 ≤ i.val then 1 else 0)⟩

private theorem scalar_single (q : Fin 6 → ℝ) (i : Fin 7) (D : ℕ) :
    scalarProduct chart q (exponentAt i D) = (chart.factor i).value q ^ D := by
  classical
  unfold scalarProduct
  rw [Finset.prod_eq_single i]
  · simp [exponentAt]
  · intro j _ hj
    simp [exponentAt,Ne.symm hj]
  · simp

def high : Expr 6 := LaurentSection.cleared chart (exponentAt 6 5) boundary

private def fourIntoSix : Fin 4 ↪ Fin 6 := ⟨![0,3,4,5],by decide +kernel⟩

set_option maxRecDepth 10000 in
private theorem boundary_value (y : Fin 6 → ℝ) : value (y ∘ fourIntoSix) (FourSectionData.terms 28) =
    (1+y 5)*value y boundary := by
  have h := SectionExpression.value_eq_of_checkMixedSlices ![2,0,0,3,2,2] 24
    (.table (SectionEmbedding.liftTable fourIntoSix (FourSectionData.terms 28)))
    (.mul (.add (constant 1) (coordinate 5)) (.table boundary)) (by decide +kernel) y
  simpa only [Expr.value,constant_value,coordinate_value,Int.cast_one,
    SectionEmbedding.value_lift _ fourIntoSix.injective] using h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
theorem high_pos (x : Fin 6 → ℝ) (hx : ∀ i, 0 ≤ x i) (h : Facts x) : 0 < high.value (raw x) := by
  let z := raw x
  let u := 1-x 2*(x 0+x 1)
  let y (i : Fin 6) := if 3 ≤ i.val then z i/u else z i
  have hpos : 0 < u := h.slack
  have hz : (chart.factor 6).value z = u := by rw [show chart.factor 6 = slack from rfl,slack_value]; rfl
  have hre : Represents chart y z := by
    refine ⟨fun i => ?_,fun i => ?_⟩
    · change 0 < scalarProduct chart z (exponentAt 6 (if 3 ≤ i.val then 1 else 0))
      rw [scalar_single,hz]
      exact pow_pos hpos _
    · change y i * scalarProduct chart z (exponentAt 6 (if 3 ≤ i.val then 1 else 0)) =
        scalarProduct chart z (exponentAt i.castSucc 1)
      have he : chart.factor i.castSucc = coordinate i := by simp [chart]
      rw [scalar_single,scalar_single,he,coordinate_value,hz,pow_one]
      by_cases hi : 3 ≤ i.val
      · simp [y,hi,ne_of_gt hpos]
      · simp [y,hi]
  have hdeg : (boundary.all (fun t => decide (LaurentSection.termBound chart (exponentAt 6 5) t))) = true := by
    decide +kernel
  have hy : y ∘ fourIntoSix = (![x 2,x 3/u,x 4/u,x 5/u] : Fin 4 → ℝ) := by
    funext i
    fin_cases i <;> rfl
  have hs : 0 < (1+y 5) := add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (hx 5) hpos.le)
  have hf := h.four
  change 0 < value (![x 2,x 3/u,x 4/u,x 5/u] : Fin 4 → ℝ) (FourSectionData.terms 28) at hf
  rw [← hy,boundary_value] at hf
  rw [high,LaurentSection.cleared_value _ _ _ _ _ hre (fun t ht =>
    of_decide_eq_true ((List.all_eq_true.mp hdeg) t ht)),scalar_single,hz]
  exact mul_pos (pow_pos hpos _) ((mul_pos_iff_of_pos_left hs).mp hf)

end OMA.MDO4.CompactRow4Anchor
