import MDO4.FiveSignCases
import MDO4.SixSectionData

/-! Strict signs from proper faces on the six-axis table. -/
namespace OMA.MDO4.SixFaceFifth

open SectionPolynomial (Term)
open SectionFactorBudget (PositiveOnBudget)

set_option maxRecDepth 40000
set_option maxHeartbeats 20000000

namespace Row16

private abbrev axes := SixSectionData.axes 66

private def gen0 : List (Term 6) := [⟨1, ![0, 0, 0, 0, 0, 0]⟩]

private theorem sign0 : PositiveOnBudget axes gen0 := fun _ x hx _ =>
  SectionSupportTable.positive_of_coefficients _ (by decide +kernel) x hx

private def gen1 : List (Term 6) := [⟨1, ![0, 0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 0, 0, 1]⟩, ⟨1, ![0, 0, 0, 1, 0, 0]⟩, ⟨1, ![0, 0, 0, 1, 0, 1]⟩, ⟨2, ![0, 1, 0, 0, 0, 0]⟩, ⟨1, ![0, 1, 0, 0, 0, 1]⟩, ⟨1, ![0, 1, 0, 1, 0, 0]⟩, ⟨1, ![0, 1, 0, 1, 0, 1]⟩, ⟨1, ![0, 2, 0, 0, 0, 0]⟩, ⟨1, ![0, 2, 0, 1, 0, 1]⟩, ⟨1, ![1, 0, 0, 0, 0, 0]⟩, ⟨1, ![1, 0, 0, 0, 0, 1]⟩, ⟨1, ![1, 0, 0, 1, 0, 0]⟩, ⟨1, ![1, 0, 0, 1, 0, 1]⟩, ⟨2, ![1, 1, 0, 0, 0, 0]⟩, ⟨1, ![1, 1, 0, 1, 0, 0]⟩, ⟨-1, ![1, 1, 0, 1, 0, 1]⟩, ⟨1, ![1, 2, 0, 0, 0, 0]⟩, ⟨-1, ![1, 2, 0, 0, 0, 1]⟩, ⟨1, ![2, 0, 0, 0, 0, 1]⟩, ⟨1, ![2, 0, 0, 1, 0, 1]⟩, ⟨1, ![2, 1, 0, 0, 0, 1]⟩]

private def embed1 : Fin 5 → Fin 6 := ![0, 1, 3, 4, 5]
private def div1 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 0, 1]⟩, ⟨1, ![0, 0, 1, 0, 0]⟩, ⟨1, ![0, 0, 1, 0, 1]⟩, ⟨2, ![0, 1, 0, 0, 0]⟩, ⟨1, ![0, 1, 0, 0, 1]⟩, ⟨1, ![0, 1, 1, 0, 0]⟩, ⟨1, ![0, 1, 1, 0, 1]⟩, ⟨1, ![0, 2, 0, 0, 0]⟩, ⟨1, ![0, 2, 1, 0, 1]⟩, ⟨1, ![1, 0, 0, 0, 0]⟩, ⟨1, ![1, 0, 0, 0, 1]⟩, ⟨1, ![1, 0, 1, 0, 0]⟩, ⟨1, ![1, 0, 1, 0, 1]⟩, ⟨2, ![1, 1, 0, 0, 0]⟩, ⟨1, ![1, 1, 1, 0, 0]⟩, ⟨-1, ![1, 1, 1, 0, 1]⟩, ⟨1, ![1, 2, 0, 0, 0]⟩, ⟨-1, ![1, 2, 0, 0, 1]⟩, ⟨1, ![2, 0, 0, 0, 1]⟩, ⟨1, ![2, 0, 1, 0, 1]⟩, ⟨1, ![2, 1, 0, 0, 1]⟩]
private def co1 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 0, 1]⟩, ⟨2, ![0, 0, 0, 1, 0]⟩, ⟨2, ![0, 0, 0, 1, 1]⟩, ⟨1, ![0, 0, 0, 2, 0]⟩, ⟨1, ![0, 0, 0, 2, 1]⟩, ⟨1, ![0, 0, 1, 0, 0]⟩, ⟨1, ![0, 0, 1, 0, 1]⟩, ⟨2, ![0, 0, 1, 1, 0]⟩, ⟨2, ![0, 0, 1, 1, 1]⟩, ⟨1, ![0, 0, 1, 2, 0]⟩, ⟨1, ![0, 0, 1, 2, 1]⟩, ⟨1, ![0, 1, 0, 0, 0]⟩, ⟨2, ![0, 1, 0, 1, 0]⟩, ⟨1, ![0, 1, 0, 2, 0]⟩]

private theorem sign1 : PositiveOnBudget axes gen1 := by
  have h : PositiveOnBudget (FiveSectionData.axes 47) div1 :=
    SectionFactorBudget.positive_factor _ (FiveSectionData.terms 47) div1 co1
      (FiveSignCases.evaluate_pos 47 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  exact SectionEmbedding.positive_of_equal_table axes 2 gen1
    (SectionEmbedding.liftTable embed1 div1) (by decide +kernel)
    (SectionEmbedding.positive_lift 0 _ axes embed1 (by decide +kernel)
      (by decide +kernel) _ h)

private def gen : Fin 2 → List (Term 6) := ![gen0, gen1]

private theorem sign (k : Fin 2) : PositiveOnBudget axes (gen k) := by
  fin_cases k
  · exact sign0
  · exact sign1

private def fac0 : List (Term 6) := [⟨1, ![0, 0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 0, 1, 0]⟩, ⟨1, ![0, 0, 1, 0, 0, 0]⟩]

private theorem factorPos0 : PositiveOnBudget axes fac0 := fun _ x hx _ =>
  SectionSupportTable.positive_of_coefficients _ (by decide +kernel) x hx

private def fac1 : List (Term 6) := [⟨1, ![0, 0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 0, 1, 0]⟩, ⟨1, ![0, 0, 1, 0, 0, 0]⟩]

private theorem factorPos1 : PositiveOnBudget axes fac1 := fun _ x hx _ =>
  SectionSupportTable.positive_of_coefficients _ (by decide +kernel) x hx

private def fac2 : List (Term 6) := [⟨1, ![0, 0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 0, 0, 1]⟩, ⟨1, ![0, 0, 0, 1, 0, 0]⟩, ⟨1, ![0, 0, 0, 1, 0, 1]⟩, ⟨1, ![0, 1, 0, 0, 0, 0]⟩]

private theorem factorPos2 : PositiveOnBudget axes fac2 := fun _ x hx _ =>
  SectionSupportTable.positive_of_coefficients _ (by decide +kernel) x hx

private def fac3 : List (Term 6) := [⟨1, ![0, 0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 0, 0, 1]⟩, ⟨1, ![0, 0, 0, 1, 0, 0]⟩, ⟨1, ![0, 0, 0, 1, 0, 1]⟩, ⟨1, ![0, 0, 1, 0, 0, 0]⟩, ⟨1, ![0, 0, 1, 0, 0, 1]⟩, ⟨1, ![0, 0, 1, 1, 0, 0]⟩, ⟨1, ![0, 0, 1, 1, 0, 1]⟩, ⟨2, ![0, 1, 0, 0, 0, 0]⟩, ⟨1, ![0, 1, 0, 0, 0, 1]⟩, ⟨1, ![0, 1, 0, 1, 0, 0]⟩, ⟨1, ![0, 1, 0, 1, 0, 1]⟩, ⟨2, ![0, 1, 1, 0, 0, 0]⟩, ⟨1, ![0, 1, 1, 0, 0, 1]⟩, ⟨1, ![0, 1, 1, 1, 0, 0]⟩, ⟨1, ![0, 1, 1, 1, 0, 1]⟩, ⟨1, ![0, 2, 0, 0, 0, 0]⟩, ⟨1, ![0, 2, 0, 1, 0, 1]⟩, ⟨1, ![0, 2, 1, 0, 0, 0]⟩, ⟨1, ![1, 0, 0, 0, 0, 0]⟩, ⟨1, ![1, 0, 0, 0, 0, 1]⟩, ⟨1, ![1, 0, 0, 1, 0, 0]⟩, ⟨1, ![1, 0, 0, 1, 0, 1]⟩, ⟨1, ![1, 0, 1, 0, 0, 0]⟩, ⟨1, ![1, 0, 1, 0, 0, 1]⟩, ⟨1, ![1, 0, 1, 1, 0, 0]⟩, ⟨1, ![1, 0, 1, 1, 0, 1]⟩, ⟨2, ![1, 1, 0, 0, 0, 0]⟩, ⟨1, ![1, 1, 0, 1, 0, 0]⟩, ⟨-1, ![1, 1, 0, 1, 0, 1]⟩, ⟨2, ![1, 1, 1, 0, 0, 0]⟩, ⟨1, ![1, 1, 1, 0, 0, 1]⟩, ⟨1, ![1, 1, 1, 1, 0, 0]⟩, ⟨1, ![1, 1, 1, 1, 0, 1]⟩, ⟨1, ![1, 2, 0, 0, 0, 0]⟩, ⟨-1, ![1, 2, 0, 0, 0, 1]⟩, ⟨1, ![1, 2, 1, 0, 0, 0]⟩, ⟨1, ![2, 0, 0, 0, 0, 1]⟩, ⟨1, ![2, 0, 0, 1, 0, 1]⟩, ⟨1, ![2, 1, 0, 0, 0, 1]⟩]

private def rem3 : List (Term 6) := [⟨1, ![0, 0, 1, 0, 0, 0]⟩, ⟨1, ![0, 0, 1, 0, 0, 1]⟩, ⟨1, ![0, 0, 1, 1, 0, 0]⟩, ⟨1, ![0, 0, 1, 1, 0, 1]⟩, ⟨2, ![0, 1, 1, 0, 0, 0]⟩, ⟨1, ![0, 1, 1, 0, 0, 1]⟩, ⟨1, ![0, 1, 1, 1, 0, 0]⟩, ⟨1, ![0, 1, 1, 1, 0, 1]⟩, ⟨1, ![0, 2, 1, 0, 0, 0]⟩, ⟨1, ![1, 0, 1, 0, 0, 0]⟩, ⟨1, ![1, 0, 1, 0, 0, 1]⟩, ⟨1, ![1, 0, 1, 1, 0, 0]⟩, ⟨1, ![1, 0, 1, 1, 0, 1]⟩, ⟨2, ![1, 1, 1, 0, 0, 0]⟩, ⟨1, ![1, 1, 1, 0, 0, 1]⟩, ⟨1, ![1, 1, 1, 1, 0, 0]⟩, ⟨1, ![1, 1, 1, 1, 0, 1]⟩, ⟨1, ![1, 2, 1, 0, 0, 0]⟩]
private def pieces3 : List (Term 6 × Fin 2) := []

private theorem factorPos3 : PositiveOnBudget axes fac3 :=
  SectionCombination.positive_of_check axes 2 1 1 fac3 gen 1
    rem3 pieces3 (by decide +kernel) (sign _) (fun p _ => sign p.2)

theorem evaluate_pos : PositiveOnBudget axes (SixSectionData.terms 66) := by
  apply SectionFactorBudget.positive_product _ _ [fac0, fac1, fac2, fac3] (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact factorPos0
  · exact factorPos1
  · exact factorPos2
  · exact factorPos3

end Row16

namespace Row17

private abbrev axes := SixSectionData.axes 73

private def gen0 : List (Term 6) := [⟨1, ![0, 0, 0, 0, 0, 0]⟩]

private theorem sign0 : PositiveOnBudget axes gen0 := fun _ x hx _ =>
  SectionSupportTable.positive_of_coefficients _ (by decide +kernel) x hx

private def gen1 : List (Term 6) := [⟨1, ![0, 0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 0, 1, 0]⟩, ⟨1, ![0, 0, 1, 0, 0, 0]⟩, ⟨1, ![1, 0, 0, 0, 0, 0]⟩, ⟨1, ![1, 0, 0, 0, 1, 0]⟩, ⟨1, ![1, 0, 1, 0, 0, 0]⟩, ⟨-1, ![1, 0, 1, 0, 1, 0]⟩, ⟨1, ![2, 0, 0, 0, 1, 0]⟩]

private def embed1 : Fin 5 → Fin 6 := ![0, 2, 3, 4, 5]
private def div1 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 1, 0]⟩, ⟨1, ![0, 1, 0, 0, 0]⟩, ⟨1, ![1, 0, 0, 0, 0]⟩, ⟨1, ![1, 0, 0, 1, 0]⟩, ⟨1, ![1, 1, 0, 0, 0]⟩, ⟨-1, ![1, 1, 0, 1, 0]⟩, ⟨1, ![2, 0, 0, 1, 0]⟩]
private def co1 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩, ⟨2, ![0, 0, 0, 0, 1]⟩, ⟨1, ![0, 0, 0, 0, 2]⟩, ⟨1, ![0, 0, 0, 1, 0]⟩, ⟨2, ![0, 0, 0, 1, 1]⟩, ⟨1, ![0, 0, 0, 1, 2]⟩, ⟨2, ![0, 0, 1, 0, 0]⟩, ⟨4, ![0, 0, 1, 0, 1]⟩, ⟨2, ![0, 0, 1, 0, 2]⟩, ⟨2, ![0, 0, 1, 1, 0]⟩, ⟨4, ![0, 0, 1, 1, 1]⟩, ⟨2, ![0, 0, 1, 1, 2]⟩, ⟨1, ![0, 0, 2, 0, 0]⟩, ⟨2, ![0, 0, 2, 0, 1]⟩, ⟨1, ![0, 0, 2, 0, 2]⟩, ⟨1, ![0, 0, 2, 1, 0]⟩, ⟨2, ![0, 0, 2, 1, 1]⟩, ⟨1, ![0, 0, 2, 1, 2]⟩, ⟨2, ![0, 1, 0, 0, 0]⟩, ⟨4, ![0, 1, 0, 0, 1]⟩, ⟨2, ![0, 1, 0, 0, 2]⟩, ⟨1, ![0, 1, 0, 1, 0]⟩, ⟨2, ![0, 1, 0, 1, 1]⟩, ⟨1, ![0, 1, 0, 1, 2]⟩, ⟨4, ![0, 1, 1, 0, 0]⟩, ⟨8, ![0, 1, 1, 0, 1]⟩, ⟨4, ![0, 1, 1, 0, 2]⟩, ⟨2, ![0, 1, 1, 1, 0]⟩, ⟨4, ![0, 1, 1, 1, 1]⟩, ⟨2, ![0, 1, 1, 1, 2]⟩, ⟨2, ![0, 1, 2, 0, 0]⟩, ⟨4, ![0, 1, 2, 0, 1]⟩, ⟨2, ![0, 1, 2, 0, 2]⟩, ⟨1, ![0, 1, 2, 1, 0]⟩, ⟨2, ![0, 1, 2, 1, 1]⟩, ⟨1, ![0, 1, 2, 1, 2]⟩, ⟨1, ![0, 2, 0, 0, 0]⟩, ⟨2, ![0, 2, 0, 0, 1]⟩, ⟨1, ![0, 2, 0, 0, 2]⟩, ⟨2, ![0, 2, 1, 0, 0]⟩, ⟨4, ![0, 2, 1, 0, 1]⟩, ⟨2, ![0, 2, 1, 0, 2]⟩, ⟨1, ![0, 2, 2, 0, 0]⟩, ⟨2, ![0, 2, 2, 0, 1]⟩, ⟨1, ![0, 2, 2, 0, 2]⟩]

private theorem sign1 : PositiveOnBudget axes gen1 := by
  have h : PositiveOnBudget (FiveSectionData.axes 57) div1 :=
    SectionFactorBudget.positive_factor _ (FiveSectionData.terms 57) div1 co1
      (FiveSignCases.evaluate_pos 57 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  exact SectionEmbedding.positive_of_equal_table axes 2 gen1
    (SectionEmbedding.liftTable embed1 div1) (by decide +kernel)
    (SectionEmbedding.positive_lift 16 _ axes embed1 (by decide +kernel)
      (by decide +kernel) _ h)

private def gen : Fin 2 → List (Term 6) := ![gen0, gen1]

private theorem sign (k : Fin 2) : PositiveOnBudget axes (gen k) := by
  fin_cases k
  · exact sign0
  · exact sign1

private def fac0 : List (Term 6) := [⟨1, ![0, 0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 1, 0, 0, 0]⟩]

private theorem factorPos0 : PositiveOnBudget axes fac0 := fun _ x hx _ =>
  SectionSupportTable.positive_of_coefficients _ (by decide +kernel) x hx

private def fac1 : List (Term 6) := [⟨1, ![0, 0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 0, 0, 1]⟩]

private theorem factorPos1 : PositiveOnBudget axes fac1 := fun _ x hx _ =>
  SectionSupportTable.positive_of_coefficients _ (by decide +kernel) x hx

private def fac2 : List (Term 6) := [⟨1, ![0, 0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 0, 0, 1]⟩]

private theorem factorPos2 : PositiveOnBudget axes fac2 := fun _ x hx _ =>
  SectionSupportTable.positive_of_coefficients _ (by decide +kernel) x hx

private def fac3 : List (Term 6) := [⟨1, ![0, 0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 0, 1, 0]⟩, ⟨1, ![0, 0, 1, 0, 0, 0]⟩]

private theorem factorPos3 : PositiveOnBudget axes fac3 := fun _ x hx _ =>
  SectionSupportTable.positive_of_coefficients _ (by decide +kernel) x hx

private def fac4 : List (Term 6) := [⟨1, ![0, 0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 1, 0, 0]⟩, ⟨1, ![0, 1, 0, 0, 0, 0]⟩]

private theorem factorPos4 : PositiveOnBudget axes fac4 := fun _ x hx _ =>
  SectionSupportTable.positive_of_coefficients _ (by decide +kernel) x hx

private def fac5 : List (Term 6) := [⟨1, ![0, 0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 1, 0, 0]⟩, ⟨1, ![0, 1, 0, 0, 0, 0]⟩]

private theorem factorPos5 : PositiveOnBudget axes fac5 := fun _ x hx _ =>
  SectionSupportTable.positive_of_coefficients _ (by decide +kernel) x hx

private def fac6 : List (Term 6) := [⟨1, ![0, 0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 0, 1, 0]⟩, ⟨1, ![0, 0, 1, 0, 0, 0]⟩, ⟨1, ![0, 1, 0, 0, 0, 0]⟩, ⟨1, ![0, 1, 0, 0, 1, 0]⟩, ⟨1, ![0, 1, 1, 0, 0, 0]⟩, ⟨1, ![1, 0, 0, 0, 0, 0]⟩, ⟨1, ![1, 0, 0, 0, 1, 0]⟩, ⟨1, ![1, 0, 1, 0, 0, 0]⟩, ⟨-1, ![1, 0, 1, 0, 1, 0]⟩, ⟨1, ![1, 1, 0, 0, 0, 0]⟩, ⟨1, ![1, 1, 0, 0, 1, 0]⟩, ⟨1, ![1, 1, 1, 0, 0, 0]⟩, ⟨1, ![2, 0, 0, 0, 1, 0]⟩]

private def rem6 : List (Term 6) := [⟨1, ![0, 1, 0, 0, 0, 0]⟩, ⟨1, ![0, 1, 0, 0, 1, 0]⟩, ⟨1, ![0, 1, 1, 0, 0, 0]⟩, ⟨1, ![1, 1, 0, 0, 0, 0]⟩, ⟨1, ![1, 1, 0, 0, 1, 0]⟩, ⟨1, ![1, 1, 1, 0, 0, 0]⟩]
private def pieces6 : List (Term 6 × Fin 2) := []

private theorem factorPos6 : PositiveOnBudget axes fac6 :=
  SectionCombination.positive_of_check axes 2 1 1 fac6 gen 1
    rem6 pieces6 (by decide +kernel) (sign _) (fun p _ => sign p.2)

theorem evaluate_pos : PositiveOnBudget axes (SixSectionData.terms 73) := by
  apply SectionFactorBudget.positive_product _ _ [fac0, fac1, fac2, fac3, fac4, fac5, fac6] (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact factorPos0
  · exact factorPos1
  · exact factorPos2
  · exact factorPos3
  · exact factorPos4
  · exact factorPos5
  · exact factorPos6

end Row17

namespace Row18

private abbrev axes := SixSectionData.axes 74

private def gen0 : List (Term 6) := [⟨1, ![0, 0, 0, 0, 0, 0]⟩]

private theorem sign0 : PositiveOnBudget axes gen0 := fun _ x hx _ =>
  SectionSupportTable.positive_of_coefficients _ (by decide +kernel) x hx

private def gen1 : List (Term 6) := [⟨1, ![0, 0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 0, 1, 0]⟩, ⟨1, ![0, 0, 0, 1, 0, 0]⟩, ⟨1, ![0, 0, 0, 1, 1, 0]⟩, ⟨1, ![0, 0, 1, 0, 0, 0]⟩, ⟨1, ![0, 0, 1, 1, 0, 0]⟩, ⟨2, ![0, 1, 0, 0, 0, 0]⟩, ⟨1, ![0, 1, 0, 0, 1, 0]⟩, ⟨1, ![0, 1, 0, 1, 0, 0]⟩, ⟨1, ![0, 1, 0, 1, 1, 0]⟩, ⟨2, ![0, 1, 1, 0, 0, 0]⟩, ⟨-1, ![0, 1, 1, 0, 1, 0]⟩, ⟨1, ![0, 1, 1, 1, 0, 0]⟩, ⟨-1, ![0, 1, 1, 1, 1, 0]⟩, ⟨1, ![0, 2, 0, 0, 0, 0]⟩, ⟨1, ![0, 2, 0, 1, 1, 0]⟩, ⟨1, ![0, 2, 1, 0, 0, 0]⟩, ⟨-1, ![0, 2, 1, 0, 1, 0]⟩]

private def embed1 : Fin 5 → Fin 6 := ![1, 2, 3, 4, 5]
private def div1 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 1, 0]⟩, ⟨1, ![0, 0, 1, 0, 0]⟩, ⟨1, ![0, 0, 1, 1, 0]⟩, ⟨1, ![0, 1, 0, 0, 0]⟩, ⟨1, ![0, 1, 1, 0, 0]⟩, ⟨2, ![1, 0, 0, 0, 0]⟩, ⟨1, ![1, 0, 0, 1, 0]⟩, ⟨1, ![1, 0, 1, 0, 0]⟩, ⟨1, ![1, 0, 1, 1, 0]⟩, ⟨2, ![1, 1, 0, 0, 0]⟩, ⟨-1, ![1, 1, 0, 1, 0]⟩, ⟨1, ![1, 1, 1, 0, 0]⟩, ⟨-1, ![1, 1, 1, 1, 0]⟩, ⟨1, ![2, 0, 0, 0, 0]⟩, ⟨1, ![2, 0, 1, 1, 0]⟩, ⟨1, ![2, 1, 0, 0, 0]⟩, ⟨-1, ![2, 1, 0, 1, 0]⟩]
private def co1 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩, ⟨2, ![0, 0, 0, 0, 1]⟩, ⟨1, ![0, 0, 0, 0, 2]⟩, ⟨1, ![0, 0, 0, 1, 0]⟩, ⟨2, ![0, 0, 0, 1, 1]⟩, ⟨1, ![0, 0, 0, 1, 2]⟩, ⟨1, ![0, 0, 1, 0, 0]⟩, ⟨2, ![0, 0, 1, 0, 1]⟩, ⟨1, ![0, 0, 1, 0, 2]⟩, ⟨1, ![0, 0, 1, 1, 0]⟩, ⟨2, ![0, 0, 1, 1, 1]⟩, ⟨1, ![0, 0, 1, 1, 2]⟩, ⟨2, ![0, 1, 0, 0, 0]⟩, ⟨4, ![0, 1, 0, 0, 1]⟩, ⟨2, ![0, 1, 0, 0, 2]⟩, ⟨1, ![0, 1, 0, 1, 0]⟩, ⟨2, ![0, 1, 0, 1, 1]⟩, ⟨1, ![0, 1, 0, 1, 2]⟩, ⟨2, ![0, 1, 1, 0, 0]⟩, ⟨4, ![0, 1, 1, 0, 1]⟩, ⟨2, ![0, 1, 1, 0, 2]⟩, ⟨1, ![0, 1, 1, 1, 0]⟩, ⟨2, ![0, 1, 1, 1, 1]⟩, ⟨1, ![0, 1, 1, 1, 2]⟩, ⟨1, ![0, 2, 0, 0, 0]⟩, ⟨2, ![0, 2, 0, 0, 1]⟩, ⟨1, ![0, 2, 0, 0, 2]⟩, ⟨1, ![0, 2, 1, 0, 0]⟩, ⟨2, ![0, 2, 1, 0, 1]⟩, ⟨1, ![0, 2, 1, 0, 2]⟩, ⟨1, ![1, 0, 0, 0, 0]⟩, ⟨2, ![1, 0, 0, 0, 1]⟩, ⟨1, ![1, 0, 0, 0, 2]⟩, ⟨2, ![1, 1, 0, 0, 0]⟩, ⟨4, ![1, 1, 0, 0, 1]⟩, ⟨2, ![1, 1, 0, 0, 2]⟩, ⟨1, ![1, 2, 0, 0, 0]⟩, ⟨2, ![1, 2, 0, 0, 1]⟩, ⟨1, ![1, 2, 0, 0, 2]⟩]

private theorem sign1 : PositiveOnBudget axes gen1 := by
  have h : PositiveOnBudget (FiveSectionData.axes 69) div1 :=
    SectionFactorBudget.positive_factor _ (FiveSectionData.terms 69) div1 co1
      (FiveSignCases.evaluate_pos 69 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  exact SectionEmbedding.positive_of_equal_table axes 2 gen1
    (SectionEmbedding.liftTable embed1 div1) (by decide +kernel)
    (SectionEmbedding.positive_lift 2 _ axes embed1 (by decide +kernel)
      (by decide +kernel) _ h)

private def gen : Fin 2 → List (Term 6) := ![gen0, gen1]

private theorem sign (k : Fin 2) : PositiveOnBudget axes (gen k) := by
  fin_cases k
  · exact sign0
  · exact sign1

private def fac0 : List (Term 6) := [⟨1, ![0, 0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 1, 0, 0, 0]⟩]

private theorem factorPos0 : PositiveOnBudget axes fac0 := fun _ x hx _ =>
  SectionSupportTable.positive_of_coefficients _ (by decide +kernel) x hx

private def fac1 : List (Term 6) := [⟨1, ![0, 0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 0, 0, 1]⟩]

private theorem factorPos1 : PositiveOnBudget axes fac1 := fun _ x hx _ =>
  SectionSupportTable.positive_of_coefficients _ (by decide +kernel) x hx

private def fac2 : List (Term 6) := [⟨1, ![0, 0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 0, 0, 1]⟩]

private theorem factorPos2 : PositiveOnBudget axes fac2 := fun _ x hx _ =>
  SectionSupportTable.positive_of_coefficients _ (by decide +kernel) x hx

private def fac3 : List (Term 6) := [⟨1, ![0, 0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 0, 1, 0]⟩, ⟨1, ![0, 0, 0, 1, 0, 0]⟩, ⟨1, ![0, 0, 0, 1, 1, 0]⟩, ⟨1, ![0, 0, 1, 0, 0, 0]⟩, ⟨1, ![0, 0, 1, 1, 0, 0]⟩, ⟨1, ![0, 1, 0, 0, 0, 0]⟩, ⟨1, ![0, 1, 1, 0, 0, 0]⟩]

private theorem factorPos3 : PositiveOnBudget axes fac3 := fun _ x hx _ =>
  SectionSupportTable.positive_of_coefficients _ (by decide +kernel) x hx

private def fac4 : List (Term 6) := [⟨1, ![0, 0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 0, 1, 0]⟩, ⟨1, ![0, 0, 0, 1, 0, 0]⟩, ⟨1, ![0, 0, 0, 1, 1, 0]⟩, ⟨1, ![0, 0, 1, 0, 0, 0]⟩, ⟨1, ![0, 0, 1, 1, 0, 0]⟩, ⟨2, ![0, 1, 0, 0, 0, 0]⟩, ⟨1, ![0, 1, 0, 0, 1, 0]⟩, ⟨1, ![0, 1, 0, 1, 0, 0]⟩, ⟨1, ![0, 1, 0, 1, 1, 0]⟩, ⟨2, ![0, 1, 1, 0, 0, 0]⟩, ⟨-1, ![0, 1, 1, 0, 1, 0]⟩, ⟨1, ![0, 1, 1, 1, 0, 0]⟩, ⟨-1, ![0, 1, 1, 1, 1, 0]⟩, ⟨1, ![0, 2, 0, 0, 0, 0]⟩, ⟨1, ![0, 2, 0, 1, 1, 0]⟩, ⟨1, ![0, 2, 1, 0, 0, 0]⟩, ⟨-1, ![0, 2, 1, 0, 1, 0]⟩, ⟨1, ![1, 0, 0, 0, 0, 0]⟩, ⟨1, ![1, 0, 0, 0, 1, 0]⟩, ⟨1, ![1, 0, 0, 1, 0, 0]⟩, ⟨1, ![1, 0, 0, 1, 1, 0]⟩, ⟨1, ![1, 0, 1, 0, 0, 0]⟩, ⟨1, ![1, 0, 1, 1, 0, 0]⟩, ⟨2, ![1, 1, 0, 0, 0, 0]⟩, ⟨1, ![1, 1, 0, 0, 1, 0]⟩, ⟨1, ![1, 1, 0, 1, 0, 0]⟩, ⟨1, ![1, 1, 0, 1, 1, 0]⟩, ⟨2, ![1, 1, 1, 0, 0, 0]⟩, ⟨1, ![1, 1, 1, 1, 0, 0]⟩, ⟨1, ![1, 2, 0, 0, 0, 0]⟩, ⟨1, ![1, 2, 1, 0, 0, 0]⟩]

private def rem4 : List (Term 6) := [⟨1, ![1, 0, 0, 0, 0, 0]⟩, ⟨1, ![1, 0, 0, 0, 1, 0]⟩, ⟨1, ![1, 0, 0, 1, 0, 0]⟩, ⟨1, ![1, 0, 0, 1, 1, 0]⟩, ⟨1, ![1, 0, 1, 0, 0, 0]⟩, ⟨1, ![1, 0, 1, 1, 0, 0]⟩, ⟨2, ![1, 1, 0, 0, 0, 0]⟩, ⟨1, ![1, 1, 0, 0, 1, 0]⟩, ⟨1, ![1, 1, 0, 1, 0, 0]⟩, ⟨1, ![1, 1, 0, 1, 1, 0]⟩, ⟨2, ![1, 1, 1, 0, 0, 0]⟩, ⟨1, ![1, 1, 1, 1, 0, 0]⟩, ⟨1, ![1, 2, 0, 0, 0, 0]⟩, ⟨1, ![1, 2, 1, 0, 0, 0]⟩]
private def pieces4 : List (Term 6 × Fin 2) := []

private theorem factorPos4 : PositiveOnBudget axes fac4 :=
  SectionCombination.positive_of_check axes 2 1 1 fac4 gen 1
    rem4 pieces4 (by decide +kernel) (sign _) (fun p _ => sign p.2)

theorem evaluate_pos : PositiveOnBudget axes (SixSectionData.terms 74) := by
  apply SectionFactorBudget.positive_product _ _ [fac0, fac1, fac2, fac3, fac4] (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact factorPos0
  · exact factorPos1
  · exact factorPos2
  · exact factorPos3
  · exact factorPos4

end Row18

namespace Row19

private abbrev axes := SixSectionData.axes 89

private def gen0 : List (Term 6) := [⟨1, ![0, 0, 0, 0, 0, 0]⟩]

private theorem sign0 : PositiveOnBudget axes gen0 := fun _ x hx _ =>
  SectionSupportTable.positive_of_coefficients _ (by decide +kernel) x hx

private def gen1 : List (Term 6) := [⟨1, ![0, 0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 0, 1, 0]⟩, ⟨1, ![0, 0, 0, 1, 0, 0]⟩, ⟨1, ![0, 0, 1, 0, 0, 0]⟩, ⟨1, ![0, 0, 1, 0, 1, 0]⟩, ⟨1, ![0, 0, 1, 1, 0, 0]⟩, ⟨1, ![1, 0, 0, 0, 0, 0]⟩, ⟨1, ![1, 0, 0, 1, 0, 0]⟩, ⟨-1, ![1, 0, 0, 1, 1, 0]⟩, ⟨1, ![1, 0, 1, 0, 0, 0]⟩, ⟨1, ![1, 0, 1, 1, 0, 0]⟩]

private def embed1 : Fin 5 → Fin 6 := ![2, 0, 3, 5, 4]
private def div1 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 0, 1]⟩, ⟨1, ![0, 0, 1, 0, 0]⟩, ⟨1, ![0, 1, 0, 0, 0]⟩, ⟨1, ![0, 1, 1, 0, 0]⟩, ⟨-1, ![0, 1, 1, 0, 1]⟩, ⟨1, ![1, 0, 0, 0, 0]⟩, ⟨1, ![1, 0, 0, 0, 1]⟩, ⟨1, ![1, 0, 1, 0, 0]⟩, ⟨1, ![1, 1, 0, 0, 0]⟩, ⟨1, ![1, 1, 1, 0, 0]⟩]
private def co1 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 0, 1]⟩, ⟨2, ![0, 0, 0, 1, 0]⟩, ⟨2, ![0, 0, 0, 1, 1]⟩, ⟨1, ![0, 0, 0, 2, 0]⟩, ⟨1, ![0, 0, 0, 2, 1]⟩, ⟨2, ![0, 0, 1, 0, 0]⟩, ⟨1, ![0, 0, 1, 0, 1]⟩, ⟨4, ![0, 0, 1, 1, 0]⟩, ⟨2, ![0, 0, 1, 1, 1]⟩, ⟨2, ![0, 0, 1, 2, 0]⟩, ⟨1, ![0, 0, 1, 2, 1]⟩, ⟨1, ![0, 0, 2, 0, 0]⟩, ⟨2, ![0, 0, 2, 1, 0]⟩, ⟨1, ![0, 0, 2, 2, 0]⟩, ⟨2, ![0, 1, 0, 0, 0]⟩, ⟨1, ![0, 1, 0, 0, 1]⟩, ⟨4, ![0, 1, 0, 1, 0]⟩, ⟨2, ![0, 1, 0, 1, 1]⟩, ⟨2, ![0, 1, 0, 2, 0]⟩, ⟨1, ![0, 1, 0, 2, 1]⟩, ⟨4, ![0, 1, 1, 0, 0]⟩, ⟨1, ![0, 1, 1, 0, 1]⟩, ⟨8, ![0, 1, 1, 1, 0]⟩, ⟨2, ![0, 1, 1, 1, 1]⟩, ⟨4, ![0, 1, 1, 2, 0]⟩, ⟨1, ![0, 1, 1, 2, 1]⟩, ⟨2, ![0, 1, 2, 0, 0]⟩, ⟨4, ![0, 1, 2, 1, 0]⟩, ⟨2, ![0, 1, 2, 2, 0]⟩, ⟨1, ![0, 2, 0, 0, 0]⟩, ⟨2, ![0, 2, 0, 1, 0]⟩, ⟨1, ![0, 2, 0, 2, 0]⟩, ⟨2, ![0, 2, 1, 0, 0]⟩, ⟨4, ![0, 2, 1, 1, 0]⟩, ⟨2, ![0, 2, 1, 2, 0]⟩, ⟨1, ![0, 2, 2, 0, 0]⟩, ⟨2, ![0, 2, 2, 1, 0]⟩, ⟨1, ![0, 2, 2, 2, 0]⟩, ⟨2, ![1, 0, 0, 0, 0]⟩, ⟨2, ![1, 0, 0, 0, 1]⟩, ⟨2, ![1, 0, 0, 1, 0]⟩, ⟨2, ![1, 0, 0, 1, 1]⟩, ⟨4, ![1, 0, 1, 0, 0]⟩, ⟨2, ![1, 0, 1, 0, 1]⟩, ⟨4, ![1, 0, 1, 1, 0]⟩, ⟨2, ![1, 0, 1, 1, 1]⟩, ⟨2, ![1, 0, 2, 0, 0]⟩, ⟨2, ![1, 0, 2, 1, 0]⟩, ⟨4, ![1, 1, 0, 0, 0]⟩, ⟨2, ![1, 1, 0, 0, 1]⟩, ⟨4, ![1, 1, 0, 1, 0]⟩, ⟨2, ![1, 1, 0, 1, 1]⟩, ⟨8, ![1, 1, 1, 0, 0]⟩, ⟨2, ![1, 1, 1, 0, 1]⟩, ⟨8, ![1, 1, 1, 1, 0]⟩, ⟨2, ![1, 1, 1, 1, 1]⟩, ⟨4, ![1, 1, 2, 0, 0]⟩, ⟨4, ![1, 1, 2, 1, 0]⟩, ⟨2, ![1, 2, 0, 0, 0]⟩, ⟨2, ![1, 2, 0, 1, 0]⟩, ⟨4, ![1, 2, 1, 0, 0]⟩, ⟨4, ![1, 2, 1, 1, 0]⟩, ⟨2, ![1, 2, 2, 0, 0]⟩, ⟨2, ![1, 2, 2, 1, 0]⟩, ⟨1, ![2, 0, 0, 0, 0]⟩, ⟨1, ![2, 0, 0, 0, 1]⟩, ⟨2, ![2, 0, 1, 0, 0]⟩, ⟨1, ![2, 0, 1, 0, 1]⟩, ⟨1, ![2, 0, 2, 0, 0]⟩, ⟨2, ![2, 1, 0, 0, 0]⟩, ⟨1, ![2, 1, 0, 0, 1]⟩, ⟨4, ![2, 1, 1, 0, 0]⟩, ⟨1, ![2, 1, 1, 0, 1]⟩, ⟨2, ![2, 1, 2, 0, 0]⟩, ⟨1, ![2, 2, 0, 0, 0]⟩, ⟨2, ![2, 2, 1, 0, 0]⟩, ⟨1, ![2, 2, 2, 0, 0]⟩]

private theorem sign1 : PositiveOnBudget axes gen1 := by
  have h : PositiveOnBudget (FiveSectionData.axes 64) div1 :=
    SectionFactorBudget.positive_factor _ (FiveSectionData.terms 64) div1 co1
      (FiveSignCases.evaluate_pos 64 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  exact SectionEmbedding.positive_of_equal_table axes 1 gen1
    (SectionEmbedding.liftTable embed1 div1) (by decide +kernel)
    (SectionEmbedding.positive_lift 13 _ axes embed1 (by decide +kernel)
      (by decide +kernel) _ h)

private def gen2 : List (Term 6) := [⟨1, ![0, 0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 0, 0, 1]⟩, ⟨1, ![0, 0, 0, 1, 0, 0]⟩, ⟨1, ![0, 0, 0, 1, 0, 1]⟩, ⟨1, ![0, 0, 1, 0, 0, 0]⟩, ⟨1, ![0, 0, 1, 1, 0, 0]⟩, ⟨1, ![0, 1, 0, 0, 0, 0]⟩, ⟨1, ![0, 1, 0, 1, 0, 0]⟩, ⟨1, ![0, 1, 1, 0, 0, 0]⟩, ⟨-1, ![0, 1, 1, 0, 0, 1]⟩, ⟨1, ![0, 1, 1, 1, 0, 0]⟩]

private def embed2 : Fin 5 → Fin 6 := ![3, 1, 2, 4, 5]
private def div2 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 0, 1]⟩, ⟨1, ![0, 0, 1, 0, 0]⟩, ⟨1, ![0, 1, 0, 0, 0]⟩, ⟨1, ![0, 1, 1, 0, 0]⟩, ⟨-1, ![0, 1, 1, 0, 1]⟩, ⟨1, ![1, 0, 0, 0, 0]⟩, ⟨1, ![1, 0, 0, 0, 1]⟩, ⟨1, ![1, 0, 1, 0, 0]⟩, ⟨1, ![1, 1, 0, 0, 0]⟩, ⟨1, ![1, 1, 1, 0, 0]⟩]
private def co2 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 0, 1]⟩, ⟨2, ![0, 0, 0, 1, 0]⟩, ⟨2, ![0, 0, 0, 1, 1]⟩, ⟨1, ![0, 0, 0, 2, 0]⟩, ⟨1, ![0, 0, 0, 2, 1]⟩, ⟨2, ![0, 0, 1, 0, 0]⟩, ⟨1, ![0, 0, 1, 0, 1]⟩, ⟨4, ![0, 0, 1, 1, 0]⟩, ⟨2, ![0, 0, 1, 1, 1]⟩, ⟨2, ![0, 0, 1, 2, 0]⟩, ⟨1, ![0, 0, 1, 2, 1]⟩, ⟨1, ![0, 0, 2, 0, 0]⟩, ⟨2, ![0, 0, 2, 1, 0]⟩, ⟨1, ![0, 0, 2, 2, 0]⟩, ⟨2, ![0, 1, 0, 0, 0]⟩, ⟨1, ![0, 1, 0, 0, 1]⟩, ⟨4, ![0, 1, 0, 1, 0]⟩, ⟨2, ![0, 1, 0, 1, 1]⟩, ⟨2, ![0, 1, 0, 2, 0]⟩, ⟨1, ![0, 1, 0, 2, 1]⟩, ⟨4, ![0, 1, 1, 0, 0]⟩, ⟨1, ![0, 1, 1, 0, 1]⟩, ⟨8, ![0, 1, 1, 1, 0]⟩, ⟨2, ![0, 1, 1, 1, 1]⟩, ⟨4, ![0, 1, 1, 2, 0]⟩, ⟨1, ![0, 1, 1, 2, 1]⟩, ⟨2, ![0, 1, 2, 0, 0]⟩, ⟨4, ![0, 1, 2, 1, 0]⟩, ⟨2, ![0, 1, 2, 2, 0]⟩, ⟨1, ![0, 2, 0, 0, 0]⟩, ⟨2, ![0, 2, 0, 1, 0]⟩, ⟨1, ![0, 2, 0, 2, 0]⟩, ⟨2, ![0, 2, 1, 0, 0]⟩, ⟨4, ![0, 2, 1, 1, 0]⟩, ⟨2, ![0, 2, 1, 2, 0]⟩, ⟨1, ![0, 2, 2, 0, 0]⟩, ⟨2, ![0, 2, 2, 1, 0]⟩, ⟨1, ![0, 2, 2, 2, 0]⟩, ⟨2, ![1, 0, 0, 0, 0]⟩, ⟨2, ![1, 0, 0, 0, 1]⟩, ⟨2, ![1, 0, 0, 1, 0]⟩, ⟨2, ![1, 0, 0, 1, 1]⟩, ⟨4, ![1, 0, 1, 0, 0]⟩, ⟨2, ![1, 0, 1, 0, 1]⟩, ⟨4, ![1, 0, 1, 1, 0]⟩, ⟨2, ![1, 0, 1, 1, 1]⟩, ⟨2, ![1, 0, 2, 0, 0]⟩, ⟨2, ![1, 0, 2, 1, 0]⟩, ⟨4, ![1, 1, 0, 0, 0]⟩, ⟨2, ![1, 1, 0, 0, 1]⟩, ⟨4, ![1, 1, 0, 1, 0]⟩, ⟨2, ![1, 1, 0, 1, 1]⟩, ⟨8, ![1, 1, 1, 0, 0]⟩, ⟨2, ![1, 1, 1, 0, 1]⟩, ⟨8, ![1, 1, 1, 1, 0]⟩, ⟨2, ![1, 1, 1, 1, 1]⟩, ⟨4, ![1, 1, 2, 0, 0]⟩, ⟨4, ![1, 1, 2, 1, 0]⟩, ⟨2, ![1, 2, 0, 0, 0]⟩, ⟨2, ![1, 2, 0, 1, 0]⟩, ⟨4, ![1, 2, 1, 0, 0]⟩, ⟨4, ![1, 2, 1, 1, 0]⟩, ⟨2, ![1, 2, 2, 0, 0]⟩, ⟨2, ![1, 2, 2, 1, 0]⟩, ⟨1, ![2, 0, 0, 0, 0]⟩, ⟨1, ![2, 0, 0, 0, 1]⟩, ⟨2, ![2, 0, 1, 0, 0]⟩, ⟨1, ![2, 0, 1, 0, 1]⟩, ⟨1, ![2, 0, 2, 0, 0]⟩, ⟨2, ![2, 1, 0, 0, 0]⟩, ⟨1, ![2, 1, 0, 0, 1]⟩, ⟨4, ![2, 1, 1, 0, 0]⟩, ⟨1, ![2, 1, 1, 0, 1]⟩, ⟨2, ![2, 1, 2, 0, 0]⟩, ⟨1, ![2, 2, 0, 0, 0]⟩, ⟨2, ![2, 2, 1, 0, 0]⟩, ⟨1, ![2, 2, 2, 0, 0]⟩]

private theorem sign2 : PositiveOnBudget axes gen2 := by
  have h : PositiveOnBudget (FiveSectionData.axes 64) div2 :=
    SectionFactorBudget.positive_factor _ (FiveSectionData.terms 64) div2 co2
      (FiveSignCases.evaluate_pos 64 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  exact SectionEmbedding.positive_of_equal_table axes 1 gen2
    (SectionEmbedding.liftTable embed2 div2) (by decide +kernel)
    (SectionEmbedding.positive_lift 21 _ axes embed2 (by decide +kernel)
      (by decide +kernel) _ h)

private def gen : Fin 3 → List (Term 6) := ![gen0, gen1, gen2]

private theorem sign (k : Fin 3) : PositiveOnBudget axes (gen k) := by
  fin_cases k
  · exact sign0
  · exact sign1
  · exact sign2

private def fac0 : List (Term 6) := [⟨1, ![0, 0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 0, 1, 0]⟩, ⟨1, ![0, 0, 0, 1, 0, 0]⟩, ⟨1, ![0, 0, 1, 0, 0, 0]⟩, ⟨1, ![0, 0, 1, 0, 1, 0]⟩, ⟨1, ![0, 0, 1, 1, 0, 0]⟩, ⟨1, ![0, 1, 0, 0, 0, 0]⟩, ⟨1, ![0, 1, 0, 0, 1, 0]⟩, ⟨1, ![0, 1, 0, 1, 0, 0]⟩, ⟨1, ![0, 1, 1, 0, 0, 0]⟩, ⟨1, ![0, 1, 1, 0, 1, 0]⟩, ⟨1, ![0, 1, 1, 1, 0, 0]⟩, ⟨1, ![1, 0, 0, 0, 0, 0]⟩, ⟨1, ![1, 0, 0, 1, 0, 0]⟩, ⟨-1, ![1, 0, 0, 1, 1, 0]⟩, ⟨1, ![1, 0, 1, 0, 0, 0]⟩, ⟨1, ![1, 0, 1, 1, 0, 0]⟩, ⟨1, ![1, 1, 0, 0, 0, 0]⟩, ⟨1, ![1, 1, 0, 1, 0, 0]⟩, ⟨1, ![1, 1, 1, 0, 0, 0]⟩]

private def rem0 : List (Term 6) := [⟨1, ![0, 1, 0, 0, 0, 0]⟩, ⟨1, ![0, 1, 0, 0, 1, 0]⟩, ⟨1, ![0, 1, 0, 1, 0, 0]⟩, ⟨1, ![0, 1, 1, 0, 0, 0]⟩, ⟨1, ![0, 1, 1, 0, 1, 0]⟩, ⟨1, ![0, 1, 1, 1, 0, 0]⟩, ⟨1, ![1, 1, 0, 0, 0, 0]⟩, ⟨1, ![1, 1, 0, 1, 0, 0]⟩, ⟨1, ![1, 1, 1, 0, 0, 0]⟩]
private def pieces0 : List (Term 6 × Fin 3) := []

private theorem factorPos0 : PositiveOnBudget axes fac0 :=
  SectionCombination.positive_of_check axes 1 1 1 fac0 gen 1
    rem0 pieces0 (by decide +kernel) (sign _) (fun p _ => sign p.2)

private def fac1 : List (Term 6) := [⟨1, ![0, 0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 0, 0, 1]⟩, ⟨1, ![0, 0, 0, 1, 0, 0]⟩, ⟨1, ![0, 0, 0, 1, 0, 1]⟩, ⟨1, ![0, 0, 1, 0, 0, 0]⟩, ⟨1, ![0, 0, 1, 1, 0, 0]⟩, ⟨1, ![0, 1, 0, 0, 0, 0]⟩, ⟨1, ![0, 1, 0, 1, 0, 0]⟩, ⟨1, ![0, 1, 1, 0, 0, 0]⟩, ⟨-1, ![0, 1, 1, 0, 0, 1]⟩, ⟨1, ![0, 1, 1, 1, 0, 0]⟩, ⟨1, ![1, 0, 0, 0, 0, 0]⟩, ⟨1, ![1, 0, 0, 0, 0, 1]⟩, ⟨1, ![1, 0, 0, 1, 0, 0]⟩, ⟨1, ![1, 0, 0, 1, 0, 1]⟩, ⟨1, ![1, 0, 1, 0, 0, 0]⟩, ⟨1, ![1, 0, 1, 1, 0, 0]⟩, ⟨1, ![1, 1, 0, 0, 0, 0]⟩, ⟨1, ![1, 1, 0, 1, 0, 0]⟩, ⟨1, ![1, 1, 1, 0, 0, 0]⟩]

private def rem1 : List (Term 6) := [⟨1, ![1, 0, 0, 0, 0, 0]⟩, ⟨1, ![1, 0, 0, 0, 0, 1]⟩, ⟨1, ![1, 0, 0, 1, 0, 0]⟩, ⟨1, ![1, 0, 0, 1, 0, 1]⟩, ⟨1, ![1, 0, 1, 0, 0, 0]⟩, ⟨1, ![1, 0, 1, 1, 0, 0]⟩, ⟨1, ![1, 1, 0, 0, 0, 0]⟩, ⟨1, ![1, 1, 0, 1, 0, 0]⟩, ⟨1, ![1, 1, 1, 0, 0, 0]⟩]
private def pieces1 : List (Term 6 × Fin 3) := []

private theorem factorPos1 : PositiveOnBudget axes fac1 :=
  SectionCombination.positive_of_check axes 1 1 1 fac1 gen 2
    rem1 pieces1 (by decide +kernel) (sign _) (fun p _ => sign p.2)

private def fac2 : List (Term 6) := [⟨1, ![0, 0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 0, 0, 1]⟩, ⟨1, ![0, 0, 0, 0, 1, 0]⟩, ⟨1, ![0, 0, 0, 0, 1, 1]⟩, ⟨1, ![0, 0, 0, 1, 0, 0]⟩, ⟨1, ![0, 0, 0, 1, 0, 1]⟩, ⟨1, ![0, 0, 1, 0, 0, 0]⟩, ⟨1, ![0, 0, 1, 0, 1, 0]⟩, ⟨1, ![0, 0, 1, 1, 0, 0]⟩, ⟨1, ![0, 1, 0, 0, 0, 0]⟩, ⟨1, ![0, 1, 0, 0, 1, 0]⟩, ⟨1, ![0, 1, 0, 1, 0, 0]⟩, ⟨1, ![0, 1, 1, 0, 0, 0]⟩, ⟨1, ![0, 1, 1, 0, 1, 0]⟩, ⟨1, ![0, 1, 1, 1, 0, 0]⟩, ⟨1, ![1, 0, 0, 0, 0, 0]⟩, ⟨1, ![1, 0, 0, 0, 0, 1]⟩, ⟨1, ![1, 0, 0, 1, 0, 0]⟩, ⟨1, ![1, 0, 0, 1, 0, 1]⟩, ⟨1, ![1, 0, 1, 0, 0, 0]⟩, ⟨1, ![1, 0, 1, 1, 0, 0]⟩, ⟨1, ![1, 1, 0, 0, 0, 0]⟩, ⟨1, ![1, 1, 0, 1, 0, 0]⟩, ⟨1, ![1, 1, 1, 0, 0, 0]⟩]

private theorem factorPos2 : PositiveOnBudget axes fac2 := fun _ x hx _ =>
  SectionSupportTable.positive_of_coefficients _ (by decide +kernel) x hx

theorem evaluate_pos : PositiveOnBudget axes (SixSectionData.terms 89) := by
  apply SectionFactorBudget.positive_product _ _ [fac0, fac1, fac2] (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact factorPos0
  · exact factorPos1
  · exact factorPos2

end Row19

end OMA.MDO4.SixFaceFifth
