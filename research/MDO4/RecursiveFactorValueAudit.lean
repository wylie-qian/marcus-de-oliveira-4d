import MDO4.RecursiveFactorValue
import MDO4.FiveSectionData

/-! A genuine five-axis quotient computed without its coefficient table. -/
namespace OMA.MDO4.RecursiveFactorValue

private def divisor18 : List (SectionPolynomial.Term 5) :=
  [⟨1, fun _ => 0⟩, ⟨1, ![0,0,0,0,1]⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem check18 : check 3 8 (FiveSectionData.terms 18) [divisor18] = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem length18 :
    (candidate 3 8 (FiveSectionData.terms 18) divisor18).length = 112 := by
  decide +kernel

theorem example_row18 (x : Fin 5 → ℝ) :
    SectionPolynomial.value x (FiveSectionData.terms 18) =
      (1+x 4) * SectionPolynomial.value x (candidate 3 8 (FiveSectionData.terms 18) divisor18) := by
  rw [value_mul_of_check 3 8 (FiveSectionData.terms 18) divisor18 check18]
  congr 1
  simp [divisor18, SectionPolynomial.value, Fin.prod_univ_succ, add_comm]

#print axioms value_product_of_check
#print axioms positive_divisor
#print axioms positive_completed
#print axioms positive_residual
#print axioms example_row18

end OMA.MDO4.RecursiveFactorValue
