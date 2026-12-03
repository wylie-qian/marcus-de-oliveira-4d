import MDO4.CompactRow4Data

/-! A common original-coordinate certificate for the three principal-cost regions. -/
namespace OMA.MDO4.CompactRow4

open scoped Matrix
open SectionExpression (Expr)
open SectionPolynomial (value)
open CompactRow4Costs (Chamber raw)
open FiveChamberCertificate (constant coordinate constant_value coordinate_value)

private def arguments : Fin 6 → Expr 6 :=
  ![coordinate 2,.add (coordinate 0) (coordinate 1),.mul (coordinate 0) (coordinate 1),
    coordinate 3,coordinate 4,coordinate 5]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem value_eq (x : Fin 6 → ℝ) : value x (SixSectionData.terms 4) =
    (1+x 5)*value (raw x) CompactRow4Polynomial.coefficients := by
  have h := SectionExpression.value_eq_of_checkMixedSlices ![2,2,2,3,2,2] 32
    (.table (SixSectionData.terms 4))
    (.mul (.add (constant 1) (coordinate 5)) (CompactRow4Core.substitute arguments CompactRow4Polynomial.coefficients))
    (by decide +kernel) x
  have he : (fun i => (arguments i).value x) = raw x := by
    funext i
    fin_cases i <;> simp [arguments,raw,Expr.value]
  simpa only [Expr.value,constant_value,coordinate_value,Int.cast_one,CompactRow4Core.substitute_value,he] using h

theorem evaluate_pos : SectionFactorBudget.PositiveOnBudget (SixSectionData.axes 4) (SixSectionData.terms 4) := by
  intro U x hx hb
  have h : ∃ r : Chamber, r.admits x := by
    rcases lt_or_ge (x 2) 1 with ha | ha
    · rcases lt_or_ge (x 0) 1 with hb' | hb'
      · rcases lt_or_ge (x 1) 1 with hc | hc
        · exact ⟨.small,ha,hb',hc⟩
        · exact ⟨.otherLarge,ha,Or.inr hc⟩
      · exact ⟨.otherLarge,ha,Or.inl hb'⟩
    · exact ⟨.pivotLarge,ha⟩
  obtain ⟨r,hr⟩ := h
  rw [SectionBudget.evaluate,SectionPolynomial.eval₂_polynomial,value_eq]
  exact mul_pos (by have := hx 5; positivity) (CompactRow4Data.value_pos r U x hx hb hr)

end OMA.MDO4.CompactRow4
