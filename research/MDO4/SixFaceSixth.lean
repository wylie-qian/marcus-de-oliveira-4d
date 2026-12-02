import MDO4.FiveSignCases
import MDO4.SixSectionData

/-! Strict signs from proper faces on the six-axis table. -/
namespace OMA.MDO4.SixFaceSixth

open SectionPolynomial (Term)
open SectionFactorBudget (PositiveOnBudget)

set_option maxRecDepth 40000
set_option maxHeartbeats 20000000

namespace Row20

private abbrev axes := SixSectionData.axes 92

private def gen0 : List (Term 6) := [⟨1, ![0, 0, 0, 0, 0, 0]⟩]

private theorem sign0 : PositiveOnBudget axes gen0 := fun _ x hx _ =>
  SectionSupportTable.positive_of_coefficients _ (by decide +kernel) x hx

private def gen1 : List (Term 6) := [⟨1, ![0, 0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 0, 0, 1]⟩, ⟨1, ![0, 0, 0, 0, 1, 0]⟩, ⟨1, ![0, 0, 0, 0, 1, 1]⟩, ⟨2, ![0, 0, 1, 0, 0, 0]⟩, ⟨1, ![0, 0, 1, 0, 0, 1]⟩, ⟨1, ![0, 0, 1, 0, 1, 0]⟩, ⟨1, ![0, 0, 1, 0, 1, 1]⟩, ⟨1, ![0, 0, 2, 0, 0, 0]⟩, ⟨1, ![0, 0, 2, 0, 1, 1]⟩, ⟨1, ![0, 1, 0, 0, 0, 0]⟩, ⟨1, ![0, 1, 0, 0, 0, 1]⟩, ⟨2, ![0, 1, 1, 0, 0, 0]⟩, ⟨1, ![0, 1, 1, 0, 0, 1]⟩, ⟨-1, ![0, 1, 1, 0, 1, 0]⟩, ⟨-1, ![0, 1, 1, 0, 1, 1]⟩, ⟨1, ![0, 1, 2, 0, 0, 0]⟩, ⟨-1, ![0, 1, 2, 0, 1, 0]⟩]

private def embed1 : Fin 5 → Fin 6 := ![2, 1, 5, 4, 3]
private def div1 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 1, 0]⟩, ⟨1, ![0, 0, 1, 0, 0]⟩, ⟨1, ![0, 0, 1, 1, 0]⟩, ⟨1, ![0, 1, 0, 0, 0]⟩, ⟨1, ![0, 1, 1, 0, 0]⟩, ⟨2, ![1, 0, 0, 0, 0]⟩, ⟨1, ![1, 0, 0, 1, 0]⟩, ⟨1, ![1, 0, 1, 0, 0]⟩, ⟨1, ![1, 0, 1, 1, 0]⟩, ⟨2, ![1, 1, 0, 0, 0]⟩, ⟨-1, ![1, 1, 0, 1, 0]⟩, ⟨1, ![1, 1, 1, 0, 0]⟩, ⟨-1, ![1, 1, 1, 1, 0]⟩, ⟨1, ![2, 0, 0, 0, 0]⟩, ⟨1, ![2, 0, 1, 1, 0]⟩, ⟨1, ![2, 1, 0, 0, 0]⟩, ⟨-1, ![2, 1, 0, 1, 0]⟩]
private def co1 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩, ⟨2, ![0, 0, 0, 0, 1]⟩, ⟨1, ![0, 0, 0, 0, 2]⟩, ⟨1, ![0, 0, 0, 1, 0]⟩, ⟨2, ![0, 0, 0, 1, 1]⟩, ⟨1, ![0, 0, 0, 1, 2]⟩, ⟨1, ![0, 0, 1, 0, 0]⟩, ⟨2, ![0, 0, 1, 0, 1]⟩, ⟨1, ![0, 0, 1, 0, 2]⟩, ⟨1, ![0, 0, 1, 1, 0]⟩, ⟨2, ![0, 0, 1, 1, 1]⟩, ⟨1, ![0, 0, 1, 1, 2]⟩, ⟨2, ![0, 1, 0, 0, 0]⟩, ⟨4, ![0, 1, 0, 0, 1]⟩, ⟨2, ![0, 1, 0, 0, 2]⟩, ⟨1, ![0, 1, 0, 1, 0]⟩, ⟨2, ![0, 1, 0, 1, 1]⟩, ⟨1, ![0, 1, 0, 1, 2]⟩, ⟨2, ![0, 1, 1, 0, 0]⟩, ⟨4, ![0, 1, 1, 0, 1]⟩, ⟨2, ![0, 1, 1, 0, 2]⟩, ⟨1, ![0, 1, 1, 1, 0]⟩, ⟨2, ![0, 1, 1, 1, 1]⟩, ⟨1, ![0, 1, 1, 1, 2]⟩, ⟨1, ![0, 2, 0, 0, 0]⟩, ⟨2, ![0, 2, 0, 0, 1]⟩, ⟨1, ![0, 2, 0, 0, 2]⟩, ⟨1, ![0, 2, 1, 0, 0]⟩, ⟨2, ![0, 2, 1, 0, 1]⟩, ⟨1, ![0, 2, 1, 0, 2]⟩, ⟨1, ![1, 0, 0, 0, 0]⟩, ⟨2, ![1, 0, 0, 0, 1]⟩, ⟨1, ![1, 0, 0, 0, 2]⟩, ⟨2, ![1, 1, 0, 0, 0]⟩, ⟨4, ![1, 1, 0, 0, 1]⟩, ⟨2, ![1, 1, 0, 0, 2]⟩, ⟨1, ![1, 2, 0, 0, 0]⟩, ⟨2, ![1, 2, 0, 0, 1]⟩, ⟨1, ![1, 2, 0, 0, 2]⟩]

private theorem sign1 : PositiveOnBudget axes gen1 := by
  have h : PositiveOnBudget (FiveSectionData.axes 69) div1 :=
    SectionFactorBudget.positive_factor _ (FiveSectionData.terms 69) div1 co1
      (FiveSignCases.evaluate_pos 69 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  exact SectionEmbedding.positive_of_equal_table axes 2 gen1
    (SectionEmbedding.liftTable embed1 div1) (by decide +kernel)
    (SectionEmbedding.positive_lift 14 _ axes embed1 (by decide +kernel)
      (by decide +kernel) _ h)

private def gen : Fin 2 → List (Term 6) := ![gen0, gen1]

private theorem sign (k : Fin 2) : PositiveOnBudget axes (gen k) := by
  fin_cases k
  · exact sign0
  · exact sign1

private def fac0 : List (Term 6) := [⟨1, ![0, 0, 0, 0, 0, 0]⟩, ⟨1, ![0, 1, 0, 0, 0, 0]⟩]

private theorem factorPos0 : PositiveOnBudget axes fac0 := fun _ x hx _ =>
  SectionSupportTable.positive_of_coefficients _ (by decide +kernel) x hx

private def fac1 : List (Term 6) := [⟨1, ![0, 0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 1, 0, 0]⟩, ⟨1, ![1, 0, 0, 0, 0, 0]⟩]

private theorem factorPos1 : PositiveOnBudget axes fac1 := fun _ x hx _ =>
  SectionSupportTable.positive_of_coefficients _ (by decide +kernel) x hx

private def fac2 : List (Term 6) := [⟨1, ![0, 0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 1, 0, 0]⟩, ⟨1, ![1, 0, 0, 0, 0, 0]⟩]

private theorem factorPos2 : PositiveOnBudget axes fac2 := fun _ x hx _ =>
  SectionSupportTable.positive_of_coefficients _ (by decide +kernel) x hx

private def fac3 : List (Term 6) := [⟨1, ![0, 0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 0, 0, 1]⟩, ⟨1, ![0, 0, 0, 0, 1, 0]⟩, ⟨1, ![0, 0, 0, 0, 1, 1]⟩, ⟨1, ![0, 0, 1, 0, 0, 0]⟩, ⟨1, ![0, 1, 0, 0, 0, 0]⟩, ⟨1, ![0, 1, 0, 0, 0, 1]⟩, ⟨1, ![0, 1, 1, 0, 0, 0]⟩]

private theorem factorPos3 : PositiveOnBudget axes fac3 := fun _ x hx _ =>
  SectionSupportTable.positive_of_coefficients _ (by decide +kernel) x hx

private def fac4 : List (Term 6) := [⟨1, ![0, 0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 0, 0, 1]⟩, ⟨1, ![0, 0, 0, 0, 1, 0]⟩, ⟨1, ![0, 0, 0, 0, 1, 1]⟩, ⟨2, ![0, 0, 1, 0, 0, 0]⟩, ⟨1, ![0, 0, 1, 0, 0, 1]⟩, ⟨1, ![0, 0, 1, 0, 1, 0]⟩, ⟨1, ![0, 0, 1, 0, 1, 1]⟩, ⟨1, ![0, 0, 2, 0, 0, 0]⟩, ⟨1, ![0, 0, 2, 0, 1, 1]⟩, ⟨1, ![0, 1, 0, 0, 0, 0]⟩, ⟨1, ![0, 1, 0, 0, 0, 1]⟩, ⟨2, ![0, 1, 1, 0, 0, 0]⟩, ⟨1, ![0, 1, 1, 0, 0, 1]⟩, ⟨-1, ![0, 1, 1, 0, 1, 0]⟩, ⟨-1, ![0, 1, 1, 0, 1, 1]⟩, ⟨1, ![0, 1, 2, 0, 0, 0]⟩, ⟨-1, ![0, 1, 2, 0, 1, 0]⟩, ⟨1, ![1, 0, 0, 0, 0, 0]⟩, ⟨1, ![1, 0, 0, 0, 0, 1]⟩, ⟨1, ![1, 0, 0, 0, 1, 0]⟩, ⟨1, ![1, 0, 0, 0, 1, 1]⟩, ⟨2, ![1, 0, 1, 0, 0, 0]⟩, ⟨1, ![1, 0, 1, 0, 0, 1]⟩, ⟨1, ![1, 0, 1, 0, 1, 0]⟩, ⟨1, ![1, 0, 1, 0, 1, 1]⟩, ⟨1, ![1, 0, 2, 0, 0, 0]⟩, ⟨1, ![1, 1, 0, 0, 0, 0]⟩, ⟨1, ![1, 1, 0, 0, 0, 1]⟩, ⟨2, ![1, 1, 1, 0, 0, 0]⟩, ⟨1, ![1, 1, 1, 0, 0, 1]⟩, ⟨1, ![1, 1, 2, 0, 0, 0]⟩]

private def rem4 : List (Term 6) := [⟨1, ![1, 0, 0, 0, 0, 0]⟩, ⟨1, ![1, 0, 0, 0, 0, 1]⟩, ⟨1, ![1, 0, 0, 0, 1, 0]⟩, ⟨1, ![1, 0, 0, 0, 1, 1]⟩, ⟨2, ![1, 0, 1, 0, 0, 0]⟩, ⟨1, ![1, 0, 1, 0, 0, 1]⟩, ⟨1, ![1, 0, 1, 0, 1, 0]⟩, ⟨1, ![1, 0, 1, 0, 1, 1]⟩, ⟨1, ![1, 0, 2, 0, 0, 0]⟩, ⟨1, ![1, 1, 0, 0, 0, 0]⟩, ⟨1, ![1, 1, 0, 0, 0, 1]⟩, ⟨2, ![1, 1, 1, 0, 0, 0]⟩, ⟨1, ![1, 1, 1, 0, 0, 1]⟩, ⟨1, ![1, 1, 2, 0, 0, 0]⟩]
private def pieces4 : List (Term 6 × Fin 2) := []

private theorem factorPos4 : PositiveOnBudget axes fac4 :=
  SectionCombination.positive_of_check axes 2 1 1 fac4 gen 1
    rem4 pieces4 (by decide +kernel) (sign _) (fun p _ => sign p.2)

theorem evaluate_pos : PositiveOnBudget axes (SixSectionData.terms 92) := by
  apply SectionFactorBudget.positive_product _ _ [fac0, fac1, fac2, fac3, fac4] (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact factorPos0
  · exact factorPos1
  · exact factorPos2
  · exact factorPos3
  · exact factorPos4

end Row20

end OMA.MDO4.SixFaceSixth
