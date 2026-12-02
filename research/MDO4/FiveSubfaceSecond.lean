import MDO4.SectionCombination
import MDO4.SectionEmbedding
import MDO4.FiveSectionData
import MDO4.NineMaximizers

/-! Positive factors from proper-face certificates. -/
namespace OMA.MDO4.FiveSubfaceSecond

open SectionPolynomial (Term)
open SectionFactorBudget (PositiveOnBudget)

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

namespace Row4

private abbrev axes := FiveSectionData.axes 12

private def gen0 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩]

private theorem sign0 : PositiveOnBudget axes gen0 := fun _ x hx _ =>
  SectionSupportTable.positive_of_coefficients _ (by decide +kernel) x hx

private def gen1 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩, ⟨-1, ![1, 1, 0, 0, 0]⟩]

private theorem sign1 : PositiveOnBudget axes gen1 := fun U =>
  PrincipalSectionPositivity.evaluate_pos_of_check U axes 1 [0] 1 _
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

private def gen2 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 0, 1]⟩, ⟨1, ![1, 0, 0, 0, 0]⟩, ⟨1, ![1, 0, 0, 0, 1]⟩, ⟨-1, ![1, 1, 0, 0, 0]⟩, ⟨-1, ![1, 1, 0, 0, 1]⟩, ⟨1, ![2, 0, 0, 0, 1]⟩, ⟨-1, ![2, 1, 0, 0, 0]⟩]

private def embed2 : Fin 3 → Fin 5 := ![0, 1, 4]
private def div2 : List (Term 3) := [⟨1, ![0, 0, 0]⟩, ⟨1, ![0, 0, 1]⟩, ⟨1, ![1, 0, 0]⟩, ⟨1, ![1, 0, 1]⟩, ⟨-1, ![1, 1, 0]⟩, ⟨-1, ![1, 1, 1]⟩, ⟨1, ![2, 0, 1]⟩, ⟨-1, ![2, 1, 0]⟩]
private def co2 : List (Term 3) := [⟨1, ![0, 0, 0]⟩, ⟨1, ![0, 0, 1]⟩, ⟨1, ![0, 1, 0]⟩, ⟨1, ![0, 1, 1]⟩]

private theorem sign2 : PositiveOnBudget axes gen2 := by
  have h : PositiveOnBudget (TripleSectionData.axes 3) div2 :=
    SectionFactorBudget.positive_factor _ (TripleSectionData.terms 3) div2 co2
      (fun U => ThreeAxisBudget.evaluate_pos U 3) (by decide +kernel) (by decide +kernel)
  exact SectionEmbedding.positive_of_equal_table axes 2 gen2
    (SectionEmbedding.liftTable embed2 div2) (by decide +kernel)
    (SectionEmbedding.positive_lift 0 _ axes embed2 (by decide +kernel)
      (by decide +kernel) _ h)

private def gen3 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 0, 1]⟩, ⟨1, ![0, 0, 1, 0, 0]⟩, ⟨1, ![1, 0, 0, 0, 0]⟩, ⟨1, ![1, 0, 0, 0, 1]⟩, ⟨1, ![1, 0, 1, 0, 0]⟩, ⟨-1, ![1, 0, 1, 0, 1]⟩, ⟨1, ![2, 0, 0, 0, 1]⟩]

private def embed3 : Fin 3 → Fin 5 := ![0, 2, 4]
private def div3 : List (Term 3) := [⟨1, ![0, 0, 0]⟩, ⟨1, ![0, 0, 1]⟩, ⟨1, ![0, 1, 0]⟩, ⟨1, ![1, 0, 0]⟩, ⟨1, ![1, 0, 1]⟩, ⟨1, ![1, 1, 0]⟩, ⟨-1, ![1, 1, 1]⟩, ⟨1, ![2, 0, 1]⟩]
private def co3 : List (Term 3) := [⟨1, ![0, 0, 0]⟩, ⟨1, ![0, 0, 1]⟩, ⟨2, ![0, 1, 0]⟩, ⟨1, ![0, 1, 1]⟩, ⟨1, ![0, 2, 0]⟩]

private theorem sign3 : PositiveOnBudget axes gen3 := by
  have h : PositiveOnBudget (TripleSectionData.axes 8) div3 :=
    SectionFactorBudget.positive_factor _ (TripleSectionData.terms 8) div3 co3
      (fun U => ThreeAxisBudget.evaluate_pos U 8) (by decide +kernel) (by decide +kernel)
  exact SectionEmbedding.positive_of_equal_table axes 2 gen3
    (SectionEmbedding.liftTable embed3 div3) (by decide +kernel)
    (SectionEmbedding.positive_lift 0 _ axes embed3 (by decide +kernel)
      (by decide +kernel) _ h)

private def gen4 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 0, 1]⟩, ⟨2, ![0, 0, 1, 0, 0]⟩, ⟨1, ![0, 0, 1, 0, 1]⟩, ⟨1, ![0, 0, 2, 0, 0]⟩, ⟨1, ![0, 1, 0, 0, 0]⟩, ⟨1, ![0, 1, 0, 0, 1]⟩, ⟨2, ![0, 1, 1, 0, 0]⟩, ⟨1, ![0, 1, 1, 0, 1]⟩, ⟨1, ![0, 1, 2, 0, 0]⟩, ⟨1, ![1, 0, 0, 0, 0]⟩, ⟨1, ![1, 0, 0, 0, 1]⟩, ⟨2, ![1, 0, 1, 0, 0]⟩, ⟨1, ![1, 0, 2, 0, 0]⟩, ⟨-1, ![1, 0, 2, 0, 1]⟩, ⟨1, ![1, 1, 1, 0, 0]⟩, ⟨1, ![1, 1, 2, 0, 0]⟩, ⟨-1, ![1, 2, 0, 0, 0]⟩, ⟨-1, ![1, 2, 0, 0, 1]⟩, ⟨-1, ![1, 2, 1, 0, 0]⟩, ⟨1, ![2, 0, 0, 0, 1]⟩, ⟨1, ![2, 0, 1, 0, 1]⟩, ⟨-1, ![2, 1, 0, 0, 0]⟩, ⟨1, ![2, 1, 0, 0, 1]⟩, ⟨-1, ![2, 1, 1, 0, 0]⟩, ⟨1, ![2, 1, 1, 0, 1]⟩, ⟨-1, ![2, 2, 0, 0, 0]⟩, ⟨-1, ![2, 2, 1, 0, 0]⟩]

private def embed4 : Fin 4 → Fin 5 := ![0, 1, 2, 4]
private def div4 : List (Term 4) := [⟨1, ![0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 1]⟩, ⟨2, ![0, 0, 1, 0]⟩, ⟨1, ![0, 0, 1, 1]⟩, ⟨1, ![0, 0, 2, 0]⟩, ⟨1, ![0, 1, 0, 0]⟩, ⟨1, ![0, 1, 0, 1]⟩, ⟨2, ![0, 1, 1, 0]⟩, ⟨1, ![0, 1, 1, 1]⟩, ⟨1, ![0, 1, 2, 0]⟩, ⟨1, ![1, 0, 0, 0]⟩, ⟨1, ![1, 0, 0, 1]⟩, ⟨2, ![1, 0, 1, 0]⟩, ⟨1, ![1, 0, 2, 0]⟩, ⟨-1, ![1, 0, 2, 1]⟩, ⟨1, ![1, 1, 1, 0]⟩, ⟨1, ![1, 1, 2, 0]⟩, ⟨-1, ![1, 2, 0, 0]⟩, ⟨-1, ![1, 2, 0, 1]⟩, ⟨-1, ![1, 2, 1, 0]⟩, ⟨1, ![2, 0, 0, 1]⟩, ⟨1, ![2, 0, 1, 1]⟩, ⟨-1, ![2, 1, 0, 0]⟩, ⟨1, ![2, 1, 0, 1]⟩, ⟨-1, ![2, 1, 1, 0]⟩, ⟨1, ![2, 1, 1, 1]⟩, ⟨-1, ![2, 2, 0, 0]⟩, ⟨-1, ![2, 2, 1, 0]⟩]
private def co4 : List (Term 4) := [⟨1, ![0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 1]⟩, ⟨1, ![0, 0, 1, 0]⟩]

private theorem sign4 : PositiveOnBudget axes gen4 := by
  have h : PositiveOnBudget (FourSectionData.axes 6) div4 :=
    SectionFactorBudget.positive_factor _ (FourSectionData.terms 6) div4 co4
      (fun U => NineMaximizers.evaluate_pos_table U 6) (by decide +kernel) (by decide +kernel)
  exact SectionEmbedding.positive_of_equal_table axes 2 gen4
    (SectionEmbedding.liftTable embed4 div4) (by decide +kernel)
    (SectionEmbedding.positive_lift 0 _ axes embed4 (by decide +kernel)
      (by decide +kernel) _ h)

private def gen : Fin 5 → List (Term 5) := ![gen0, gen1, gen2, gen3, gen4]

private theorem sign (k : Fin 5) : PositiveOnBudget axes (gen k) := by
  fin_cases k
  · exact sign0
  · exact sign1
  · exact sign2
  · exact sign3
  · exact sign4

private def fac0 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 0, 1]⟩, ⟨1, ![0, 0, 1, 0, 0]⟩]

private theorem factorPos0 : PositiveOnBudget axes fac0 := fun _ x hx _ =>
  SectionSupportTable.positive_of_coefficients _ (by decide +kernel) x hx

private def fac1 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 1, 0]⟩]

private theorem factorPos1 : PositiveOnBudget axes fac1 := fun _ x hx _ =>
  SectionSupportTable.positive_of_coefficients _ (by decide +kernel) x hx

private def fac2 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 0, 1]⟩, ⟨2, ![0, 0, 0, 1, 0]⟩, ⟨2, ![0, 0, 0, 1, 1]⟩, ⟨1, ![0, 0, 0, 2, 0]⟩, ⟨1, ![0, 0, 0, 2, 1]⟩, ⟨2, ![0, 0, 1, 0, 0]⟩, ⟨1, ![0, 0, 1, 0, 1]⟩, ⟨4, ![0, 0, 1, 1, 0]⟩, ⟨2, ![0, 0, 1, 1, 1]⟩, ⟨2, ![0, 0, 1, 2, 0]⟩, ⟨1, ![0, 0, 1, 2, 1]⟩, ⟨1, ![0, 0, 2, 0, 0]⟩, ⟨2, ![0, 0, 2, 1, 0]⟩, ⟨1, ![0, 0, 2, 2, 0]⟩, ⟨1, ![0, 1, 0, 0, 0]⟩, ⟨1, ![0, 1, 0, 0, 1]⟩, ⟨2, ![0, 1, 0, 1, 0]⟩, ⟨2, ![0, 1, 0, 1, 1]⟩, ⟨1, ![0, 1, 0, 2, 0]⟩, ⟨1, ![0, 1, 0, 2, 1]⟩, ⟨2, ![0, 1, 1, 0, 0]⟩, ⟨1, ![0, 1, 1, 0, 1]⟩, ⟨4, ![0, 1, 1, 1, 0]⟩, ⟨2, ![0, 1, 1, 1, 1]⟩, ⟨2, ![0, 1, 1, 2, 0]⟩, ⟨1, ![0, 1, 1, 2, 1]⟩, ⟨1, ![0, 1, 2, 0, 0]⟩, ⟨2, ![0, 1, 2, 1, 0]⟩, ⟨1, ![0, 1, 2, 2, 0]⟩, ⟨1, ![1, 0, 0, 0, 0]⟩, ⟨1, ![1, 0, 0, 0, 1]⟩, ⟨2, ![1, 0, 0, 1, 0]⟩, ⟨2, ![1, 0, 0, 1, 1]⟩, ⟨1, ![1, 0, 0, 2, 0]⟩, ⟨1, ![1, 0, 0, 2, 1]⟩, ⟨2, ![1, 0, 1, 0, 0]⟩, ⟨4, ![1, 0, 1, 1, 0]⟩, ⟨1, ![1, 0, 1, 1, 1]⟩, ⟨2, ![1, 0, 1, 2, 0]⟩, ⟨1, ![1, 0, 1, 2, 1]⟩, ⟨1, ![1, 0, 2, 0, 0]⟩, ⟨-1, ![1, 0, 2, 0, 1]⟩, ⟨2, ![1, 0, 2, 1, 0]⟩, ⟨-1, ![1, 0, 2, 1, 1]⟩, ⟨1, ![1, 0, 2, 2, 0]⟩, ⟨1, ![1, 1, 0, 1, 0]⟩, ⟨1, ![1, 1, 0, 1, 1]⟩, ⟨1, ![1, 1, 0, 2, 0]⟩, ⟨1, ![1, 1, 0, 2, 1]⟩, ⟨1, ![1, 1, 1, 0, 0]⟩, ⟨2, ![1, 1, 1, 1, 0]⟩, ⟨1, ![1, 1, 1, 2, 0]⟩, ⟨1, ![1, 1, 2, 0, 0]⟩, ⟨1, ![1, 1, 2, 1, 0]⟩, ⟨-1, ![1, 2, 0, 0, 0]⟩, ⟨-1, ![1, 2, 0, 0, 1]⟩, ⟨-1, ![1, 2, 0, 1, 0]⟩, ⟨-1, ![1, 2, 0, 1, 1]⟩, ⟨-1, ![1, 2, 1, 0, 0]⟩, ⟨-1, ![1, 2, 1, 1, 0]⟩, ⟨1, ![2, 0, 0, 0, 1]⟩, ⟨1, ![2, 0, 0, 1, 1]⟩, ⟨1, ![2, 0, 1, 0, 1]⟩, ⟨1, ![2, 0, 1, 1, 1]⟩, ⟨-1, ![2, 1, 0, 0, 0]⟩, ⟨1, ![2, 1, 0, 0, 1]⟩, ⟨-1, ![2, 1, 0, 1, 0]⟩, ⟨1, ![2, 1, 0, 1, 1]⟩, ⟨-1, ![2, 1, 1, 0, 0]⟩, ⟨1, ![2, 1, 1, 0, 1]⟩, ⟨-1, ![2, 1, 1, 1, 0]⟩, ⟨-1, ![2, 2, 0, 0, 0]⟩, ⟨-1, ![2, 2, 0, 1, 0]⟩, ⟨-1, ![2, 2, 1, 0, 0]⟩]

private def rem2 : List (Term 5) := [⟨2, ![0, 0, 0, 1, 0]⟩, ⟨2, ![0, 0, 0, 1, 1]⟩, ⟨1, ![0, 0, 0, 2, 0]⟩, ⟨1, ![0, 0, 0, 2, 1]⟩, ⟨3, ![0, 0, 1, 1, 0]⟩, ⟨1, ![0, 0, 1, 1, 1]⟩, ⟨2, ![0, 0, 1, 2, 0]⟩, ⟨1, ![0, 0, 1, 2, 1]⟩, ⟨1, ![0, 0, 2, 1, 0]⟩, ⟨1, ![0, 0, 2, 2, 0]⟩, ⟨1, ![0, 1, 0, 1, 0]⟩, ⟨1, ![0, 1, 0, 1, 1]⟩, ⟨1, ![0, 1, 0, 2, 0]⟩, ⟨1, ![0, 1, 0, 2, 1]⟩, ⟨3, ![0, 1, 1, 1, 0]⟩, ⟨2, ![0, 1, 1, 1, 1]⟩, ⟨2, ![0, 1, 1, 2, 0]⟩, ⟨1, ![0, 1, 1, 2, 1]⟩, ⟨2, ![0, 1, 2, 1, 0]⟩, ⟨1, ![0, 1, 2, 2, 0]⟩, ⟨1, ![1, 0, 0, 1, 0]⟩, ⟨2, ![1, 0, 0, 1, 1]⟩, ⟨1, ![1, 0, 0, 2, 0]⟩, ⟨1, ![1, 0, 0, 2, 1]⟩, ⟨2, ![1, 0, 1, 1, 0]⟩, ⟨2, ![1, 0, 1, 2, 0]⟩, ⟨1, ![1, 0, 1, 2, 1]⟩, ⟨1, ![1, 0, 2, 1, 0]⟩, ⟨1, ![1, 0, 2, 2, 0]⟩, ⟨1, ![1, 1, 0, 2, 0]⟩, ⟨1, ![1, 1, 0, 2, 1]⟩, ⟨2, ![1, 1, 1, 1, 0]⟩, ⟨1, ![1, 1, 1, 2, 0]⟩, ⟨1, ![1, 1, 2, 1, 0]⟩, ⟨1, ![2, 0, 0, 1, 1]⟩]
private def pieces2 : List (Term 5 × Fin 5) := [  (⟨1, ![0, 1, 1, 1, 0]⟩, 1),
  (⟨1, ![1, 0, 0, 1, 0]⟩, 1),
  (⟨1, ![1, 0, 1, 1, 0]⟩, 1),
  (⟨1, ![0, 1, 0, 1, 0]⟩, 2),
  (⟨1, ![0, 0, 1, 1, 0]⟩, 3)]

private theorem factorPos2 : PositiveOnBudget axes fac2 :=
  SectionCombination.positive_of_check axes 2 1 1 fac2 gen 4
    rem2 pieces2 (by decide +kernel) (sign _) (fun p _ => sign p.2)

theorem evaluate_pos : PositiveOnBudget axes (FiveSectionData.terms 12) := by
  apply SectionFactorBudget.positive_product _ _ [fac0, fac1, fac2] (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact factorPos0
  · exact factorPos1
  · exact factorPos2

end Row4

namespace Row5

private abbrev axes := FiveSectionData.axes 23

private def gen0 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩]

private theorem sign0 : PositiveOnBudget axes gen0 := fun _ x hx _ =>
  SectionSupportTable.positive_of_coefficients _ (by decide +kernel) x hx

private def gen1 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩, ⟨-1, ![1, 1, 0, 0, 0]⟩]

private theorem sign1 : PositiveOnBudget axes gen1 := fun U =>
  PrincipalSectionPositivity.evaluate_pos_of_check U axes 1 [0] 1 _
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

private def gen2 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 1, 0]⟩, ⟨1, ![1, 0, 0, 0, 0]⟩, ⟨1, ![1, 0, 0, 1, 0]⟩, ⟨-1, ![1, 1, 0, 0, 0]⟩, ⟨-1, ![1, 1, 0, 1, 0]⟩, ⟨1, ![2, 0, 0, 1, 0]⟩, ⟨-1, ![2, 1, 0, 0, 0]⟩]

private def embed2 : Fin 3 → Fin 5 := ![0, 1, 3]
private def div2 : List (Term 3) := [⟨1, ![0, 0, 0]⟩, ⟨1, ![0, 0, 1]⟩, ⟨1, ![1, 0, 0]⟩, ⟨1, ![1, 0, 1]⟩, ⟨-1, ![1, 1, 0]⟩, ⟨-1, ![1, 1, 1]⟩, ⟨1, ![2, 0, 1]⟩, ⟨-1, ![2, 1, 0]⟩]
private def co2 : List (Term 3) := [⟨1, ![0, 0, 0]⟩, ⟨1, ![0, 0, 1]⟩, ⟨1, ![0, 1, 0]⟩, ⟨1, ![0, 1, 1]⟩]

private theorem sign2 : PositiveOnBudget axes gen2 := by
  have h : PositiveOnBudget (TripleSectionData.axes 3) div2 :=
    SectionFactorBudget.positive_factor _ (TripleSectionData.terms 3) div2 co2
      (fun U => ThreeAxisBudget.evaluate_pos U 3) (by decide +kernel) (by decide +kernel)
  exact SectionEmbedding.positive_of_equal_table axes 2 gen2
    (SectionEmbedding.liftTable embed2 div2) (by decide +kernel)
    (SectionEmbedding.positive_lift 0 _ axes embed2 (by decide +kernel)
      (by decide +kernel) _ h)

private def gen3 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 0, 1]⟩, ⟨1, ![1, 0, 0, 0, 0]⟩, ⟨1, ![1, 0, 0, 0, 1]⟩, ⟨-1, ![1, 1, 0, 0, 0]⟩, ⟨-1, ![1, 1, 0, 0, 1]⟩, ⟨1, ![2, 0, 0, 0, 1]⟩, ⟨-1, ![2, 1, 0, 0, 0]⟩]

private def embed3 : Fin 3 → Fin 5 := ![0, 1, 4]
private def div3 : List (Term 3) := [⟨1, ![0, 0, 0]⟩, ⟨1, ![0, 0, 1]⟩, ⟨1, ![1, 0, 0]⟩, ⟨1, ![1, 0, 1]⟩, ⟨-1, ![1, 1, 0]⟩, ⟨-1, ![1, 1, 1]⟩, ⟨1, ![2, 0, 1]⟩, ⟨-1, ![2, 1, 0]⟩]
private def co3 : List (Term 3) := [⟨1, ![0, 0, 0]⟩, ⟨1, ![0, 0, 1]⟩, ⟨1, ![0, 1, 0]⟩, ⟨1, ![0, 1, 1]⟩]

private theorem sign3 : PositiveOnBudget axes gen3 := by
  have h : PositiveOnBudget (TripleSectionData.axes 3) div3 :=
    SectionFactorBudget.positive_factor _ (TripleSectionData.terms 3) div3 co3
      (fun U => ThreeAxisBudget.evaluate_pos U 3) (by decide +kernel) (by decide +kernel)
  exact SectionEmbedding.positive_of_equal_table axes 2 gen3
    (SectionEmbedding.liftTable embed3 div3) (by decide +kernel)
    (SectionEmbedding.positive_lift 16 _ axes embed3 (by decide +kernel)
      (by decide +kernel) _ h)

private def gen4 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 0, 1]⟩, ⟨1, ![0, 0, 0, 1, 0]⟩, ⟨1, ![0, 0, 0, 1, 1]⟩, ⟨1, ![1, 0, 0, 0, 0]⟩, ⟨1, ![1, 0, 0, 0, 1]⟩, ⟨1, ![1, 0, 0, 1, 0]⟩, ⟨1, ![1, 0, 0, 1, 1]⟩, ⟨-1, ![1, 1, 0, 0, 0]⟩, ⟨-1, ![1, 1, 0, 0, 1]⟩, ⟨-1, ![1, 1, 0, 1, 0]⟩, ⟨-1, ![1, 1, 0, 1, 1]⟩, ⟨1, ![2, 0, 0, 0, 1]⟩, ⟨1, ![2, 0, 0, 1, 0]⟩, ⟨-2, ![2, 0, 0, 1, 1]⟩, ⟨-1, ![2, 1, 0, 0, 0]⟩, ⟨1, ![2, 1, 0, 1, 1]⟩]

private def embed4 : Fin 4 → Fin 5 := ![0, 1, 3, 4]
private def div4 : List (Term 4) := [⟨1, ![0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 1]⟩, ⟨1, ![0, 0, 1, 0]⟩, ⟨1, ![0, 0, 1, 1]⟩, ⟨1, ![1, 0, 0, 0]⟩, ⟨1, ![1, 0, 0, 1]⟩, ⟨1, ![1, 0, 1, 0]⟩, ⟨1, ![1, 0, 1, 1]⟩, ⟨-1, ![1, 1, 0, 0]⟩, ⟨-1, ![1, 1, 0, 1]⟩, ⟨-1, ![1, 1, 1, 0]⟩, ⟨-1, ![1, 1, 1, 1]⟩, ⟨1, ![2, 0, 0, 1]⟩, ⟨1, ![2, 0, 1, 0]⟩, ⟨-2, ![2, 0, 1, 1]⟩, ⟨-1, ![2, 1, 0, 0]⟩, ⟨1, ![2, 1, 1, 1]⟩]
private def co4 : List (Term 4) := [⟨1, ![0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 1]⟩, ⟨1, ![0, 0, 1, 0]⟩, ⟨1, ![0, 0, 1, 1]⟩, ⟨1, ![0, 1, 0, 0]⟩, ⟨1, ![0, 1, 0, 1]⟩, ⟨1, ![0, 1, 1, 0]⟩, ⟨1, ![0, 1, 1, 1]⟩]

private theorem sign4 : PositiveOnBudget axes gen4 := by
  have h : PositiveOnBudget (FourSectionData.axes 10) div4 :=
    SectionFactorBudget.positive_factor _ (FourSectionData.terms 10) div4 co4
      (fun U => NineMaximizers.evaluate_pos_table U 10) (by decide +kernel) (by decide +kernel)
  exact SectionEmbedding.positive_of_equal_table axes 2 gen4
    (SectionEmbedding.liftTable embed4 div4) (by decide +kernel)
    (SectionEmbedding.positive_lift 0 _ axes embed4 (by decide +kernel)
      (by decide +kernel) _ h)

private def gen : Fin 5 → List (Term 5) := ![gen0, gen1, gen2, gen3, gen4]

private theorem sign (k : Fin 5) : PositiveOnBudget axes (gen k) := by
  fin_cases k
  · exact sign0
  · exact sign1
  · exact sign2
  · exact sign3
  · exact sign4

private def fac0 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩, ⟨1, ![0, 1, 0, 0, 0]⟩]

private theorem factorPos0 : PositiveOnBudget axes fac0 := fun _ x hx _ =>
  SectionSupportTable.positive_of_coefficients _ (by decide +kernel) x hx

private def fac1 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩, ⟨2, ![0, 0, 0, 0, 1]⟩, ⟨1, ![0, 0, 0, 0, 2]⟩, ⟨2, ![0, 0, 0, 1, 0]⟩, ⟨4, ![0, 0, 0, 1, 1]⟩, ⟨2, ![0, 0, 0, 1, 2]⟩, ⟨1, ![0, 0, 0, 2, 0]⟩, ⟨2, ![0, 0, 0, 2, 1]⟩, ⟨1, ![0, 0, 0, 2, 2]⟩, ⟨2, ![0, 0, 1, 0, 0]⟩, ⟨4, ![0, 0, 1, 0, 1]⟩, ⟨2, ![0, 0, 1, 0, 2]⟩, ⟨4, ![0, 0, 1, 1, 0]⟩, ⟨8, ![0, 0, 1, 1, 1]⟩, ⟨4, ![0, 0, 1, 1, 2]⟩, ⟨2, ![0, 0, 1, 2, 0]⟩, ⟨4, ![0, 0, 1, 2, 1]⟩, ⟨2, ![0, 0, 1, 2, 2]⟩, ⟨1, ![0, 0, 2, 0, 0]⟩, ⟨2, ![0, 0, 2, 0, 1]⟩, ⟨1, ![0, 0, 2, 0, 2]⟩, ⟨2, ![0, 0, 2, 1, 0]⟩, ⟨4, ![0, 0, 2, 1, 1]⟩, ⟨2, ![0, 0, 2, 1, 2]⟩, ⟨1, ![0, 0, 2, 2, 0]⟩, ⟨2, ![0, 0, 2, 2, 1]⟩, ⟨1, ![0, 0, 2, 2, 2]⟩, ⟨1, ![1, 0, 0, 0, 0]⟩, ⟨2, ![1, 0, 0, 0, 1]⟩, ⟨1, ![1, 0, 0, 0, 2]⟩, ⟨2, ![1, 0, 0, 1, 0]⟩, ⟨4, ![1, 0, 0, 1, 1]⟩, ⟨2, ![1, 0, 0, 1, 2]⟩, ⟨1, ![1, 0, 0, 2, 0]⟩, ⟨2, ![1, 0, 0, 2, 1]⟩, ⟨1, ![1, 0, 0, 2, 2]⟩, ⟨2, ![1, 0, 1, 0, 0]⟩, ⟨4, ![1, 0, 1, 0, 1]⟩, ⟨2, ![1, 0, 1, 0, 2]⟩, ⟨4, ![1, 0, 1, 1, 0]⟩, ⟨10, ![1, 0, 1, 1, 1]⟩, ⟨6, ![1, 0, 1, 1, 2]⟩, ⟨2, ![1, 0, 1, 2, 0]⟩, ⟨6, ![1, 0, 1, 2, 1]⟩, ⟨4, ![1, 0, 1, 2, 2]⟩, ⟨1, ![1, 0, 2, 0, 0]⟩, ⟨2, ![1, 0, 2, 0, 1]⟩, ⟨1, ![1, 0, 2, 0, 2]⟩, ⟨2, ![1, 0, 2, 1, 0]⟩, ⟨6, ![1, 0, 2, 1, 1]⟩, ⟨4, ![1, 0, 2, 1, 2]⟩, ⟨1, ![1, 0, 2, 2, 0]⟩, ⟨4, ![1, 0, 2, 2, 1]⟩, ⟨3, ![1, 0, 2, 2, 2]⟩, ⟨-1, ![1, 1, 0, 0, 0]⟩, ⟨-2, ![1, 1, 0, 0, 1]⟩, ⟨-1, ![1, 1, 0, 0, 2]⟩, ⟨-2, ![1, 1, 0, 1, 0]⟩, ⟨-4, ![1, 1, 0, 1, 1]⟩, ⟨-2, ![1, 1, 0, 1, 2]⟩, ⟨-1, ![1, 1, 0, 2, 0]⟩, ⟨-2, ![1, 1, 0, 2, 1]⟩, ⟨-1, ![1, 1, 0, 2, 2]⟩, ⟨-2, ![1, 1, 1, 0, 0]⟩, ⟨-4, ![1, 1, 1, 0, 1]⟩, ⟨-2, ![1, 1, 1, 0, 2]⟩, ⟨-4, ![1, 1, 1, 1, 0]⟩, ⟨-8, ![1, 1, 1, 1, 1]⟩, ⟨-4, ![1, 1, 1, 1, 2]⟩, ⟨-2, ![1, 1, 1, 2, 0]⟩, ⟨-4, ![1, 1, 1, 2, 1]⟩, ⟨-2, ![1, 1, 1, 2, 2]⟩, ⟨-1, ![1, 1, 2, 0, 0]⟩, ⟨-2, ![1, 1, 2, 0, 1]⟩, ⟨-1, ![1, 1, 2, 0, 2]⟩, ⟨-2, ![1, 1, 2, 1, 0]⟩, ⟨-4, ![1, 1, 2, 1, 1]⟩, ⟨-2, ![1, 1, 2, 1, 2]⟩, ⟨-1, ![1, 1, 2, 2, 0]⟩, ⟨-2, ![1, 1, 2, 2, 1]⟩, ⟨-1, ![1, 1, 2, 2, 2]⟩, ⟨1, ![2, 0, 0, 0, 1]⟩, ⟨1, ![2, 0, 0, 0, 2]⟩, ⟨1, ![2, 0, 0, 1, 0]⟩, ⟨-1, ![2, 0, 0, 1, 2]⟩, ⟨1, ![2, 0, 0, 2, 0]⟩, ⟨-1, ![2, 0, 0, 2, 1]⟩, ⟨-2, ![2, 0, 0, 2, 2]⟩, ⟨2, ![2, 0, 1, 0, 1]⟩, ⟨2, ![2, 0, 1, 0, 2]⟩, ⟨2, ![2, 0, 1, 1, 0]⟩, ⟨1, ![2, 0, 1, 1, 1]⟩, ⟨-1, ![2, 0, 1, 1, 2]⟩, ⟨2, ![2, 0, 1, 2, 0]⟩, ⟨-1, ![2, 0, 1, 2, 1]⟩, ⟨-3, ![2, 0, 1, 2, 2]⟩, ⟨1, ![2, 0, 2, 0, 1]⟩, ⟨1, ![2, 0, 2, 0, 2]⟩, ⟨1, ![2, 0, 2, 1, 0]⟩, ⟨1, ![2, 0, 2, 1, 1]⟩, ⟨1, ![2, 0, 2, 2, 0]⟩, ⟨-1, ![2, 1, 0, 0, 0]⟩, ⟨-1, ![2, 1, 0, 0, 1]⟩, ⟨-1, ![2, 1, 0, 1, 0]⟩, ⟨1, ![2, 1, 0, 1, 2]⟩, ⟨1, ![2, 1, 0, 2, 1]⟩, ⟨1, ![2, 1, 0, 2, 2]⟩, ⟨-2, ![2, 1, 1, 0, 0]⟩, ⟨-2, ![2, 1, 1, 0, 1]⟩, ⟨-2, ![2, 1, 1, 1, 0]⟩, ⟨-1, ![2, 1, 1, 1, 1]⟩, ⟨1, ![2, 1, 1, 1, 2]⟩, ⟨1, ![2, 1, 1, 2, 1]⟩, ⟨1, ![2, 1, 1, 2, 2]⟩, ⟨-1, ![2, 1, 2, 0, 0]⟩, ⟨-1, ![2, 1, 2, 0, 1]⟩, ⟨-1, ![2, 1, 2, 1, 0]⟩, ⟨-1, ![2, 1, 2, 1, 1]⟩]

private def rem1 : List (Term 5) := [⟨3, ![1, 0, 1, 1, 0]⟩, ⟨48, ![1, 0, 1, 1, 1]⟩, ⟨40, ![1, 0, 1, 1, 2]⟩, ⟨32, ![1, 0, 1, 2, 1]⟩, ⟨36, ![1, 0, 1, 2, 2]⟩, ⟨48, ![1, 0, 2, 1, 1]⟩, ⟨64, ![1, 0, 2, 1, 2]⟩, ⟨32, ![1, 0, 2, 2, 1]⟩, ⟨72, ![1, 0, 2, 2, 2]⟩, ⟨3, ![2, 0, 1, 1, 0]⟩, ⟨36, ![2, 0, 1, 1, 1]⟩, ⟨48, ![2, 0, 2, 1, 1]⟩]
private def pieces1 : List (Term 5 × Fin 5) := [  (⟨3, ![0, 0, 1, 1, 0]⟩, 1),
  (⟨3, ![0, 0, 1, 2, 2]⟩, 1),
  (⟨24, ![0, 0, 2, 1, 2]⟩, 1),
  (⟨24, ![0, 0, 2, 2, 2]⟩, 1),
  (⟨8, ![1, 0, 1, 1, 2]⟩, 1),
  (⟨16, ![1, 0, 1, 2, 1]⟩, 1),
  (⟨15, ![1, 0, 1, 2, 2]⟩, 1),
  (⟨8, ![1, 0, 2, 1, 2]⟩, 1),
  (⟨16, ![1, 0, 2, 2, 1]⟩, 1),
  (⟨8, ![0, 0, 1, 1, 0]⟩, 2),
  (⟨17, ![0, 0, 1, 1, 1]⟩, 2),
  (⟨6, ![0, 0, 1, 1, 2]⟩, 2),
  (⟨8, ![0, 0, 2, 1, 0]⟩, 2),
  (⟨32, ![0, 0, 2, 1, 1]⟩, 2),
  (⟨3, ![0, 0, 1, 0, 0]⟩, 3),
  (⟨10, ![0, 0, 1, 0, 1]⟩, 3),
  (⟨13, ![0, 0, 1, 1, 1]⟩, 3),
  (⟨16, ![0, 0, 2, 0, 1]⟩, 3),
  (⟨16, ![0, 0, 2, 1, 1]⟩, 3),
  (⟨24, ![0, 0, 0, 0, 1]⟩, 4),
  (⟨24, ![0, 0, 0, 1, 0]⟩, 4),
  (⟨24, ![0, 0, 0, 1, 1]⟩, 4),
  (⟨45, ![0, 0, 1, 0, 0]⟩, 4),
  (⟨38, ![0, 0, 1, 0, 1]⟩, 4),
  (⟨40, ![0, 0, 1, 1, 0]⟩, 4),
  (⟨39, ![0, 0, 1, 1, 1]⟩, 4),
  (⟨24, ![0, 0, 2, 0, 0]⟩, 4),
  (⟨8, ![0, 0, 2, 0, 1]⟩, 4),
  (⟨16, ![0, 0, 2, 1, 0]⟩, 4)]

private theorem factorPos1 : PositiveOnBudget axes fac1 :=
  SectionCombination.positive_of_check axes 2 24 24 fac1 gen 4
    rem1 pieces1 (by decide +kernel) (sign _) (fun p _ => sign p.2)

theorem evaluate_pos : PositiveOnBudget axes (FiveSectionData.terms 23) := by
  apply SectionFactorBudget.positive_product _ _ [fac0, fac1] (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact factorPos0
  · exact factorPos1

end Row5

namespace Row6

private abbrev axes := FiveSectionData.axes 26

private def gen0 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩]

private theorem sign0 : PositiveOnBudget axes gen0 := fun _ x hx _ =>
  SectionSupportTable.positive_of_coefficients _ (by decide +kernel) x hx

private def gen1 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩, ⟨-1, ![1, 1, 0, 0, 0]⟩]

private theorem sign1 : PositiveOnBudget axes gen1 := fun U =>
  PrincipalSectionPositivity.evaluate_pos_of_check U axes 1 [0] 1 _
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

private def gen2 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 1, 0, 0]⟩, ⟨1, ![1, 0, 0, 0, 0]⟩, ⟨1, ![1, 0, 1, 0, 0]⟩, ⟨-1, ![1, 1, 0, 0, 0]⟩, ⟨-1, ![1, 1, 1, 0, 0]⟩, ⟨1, ![2, 0, 1, 0, 0]⟩, ⟨-1, ![2, 1, 0, 0, 0]⟩]

private def embed2 : Fin 3 → Fin 5 := ![0, 1, 2]
private def div2 : List (Term 3) := [⟨1, ![0, 0, 0]⟩, ⟨1, ![0, 0, 1]⟩, ⟨1, ![1, 0, 0]⟩, ⟨1, ![1, 0, 1]⟩, ⟨-1, ![1, 1, 0]⟩, ⟨-1, ![1, 1, 1]⟩, ⟨1, ![2, 0, 1]⟩, ⟨-1, ![2, 1, 0]⟩]
private def co2 : List (Term 3) := [⟨1, ![0, 0, 0]⟩, ⟨1, ![0, 0, 1]⟩, ⟨1, ![0, 1, 0]⟩, ⟨1, ![0, 1, 1]⟩]

private theorem sign2 : PositiveOnBudget axes gen2 := by
  have h : PositiveOnBudget (TripleSectionData.axes 3) div2 :=
    SectionFactorBudget.positive_factor _ (TripleSectionData.terms 3) div2 co2
      (fun U => ThreeAxisBudget.evaluate_pos U 3) (by decide +kernel) (by decide +kernel)
  exact SectionEmbedding.positive_of_equal_table axes 2 gen2
    (SectionEmbedding.liftTable embed2 div2) (by decide +kernel)
    (SectionEmbedding.positive_lift 0 _ axes embed2 (by decide +kernel)
      (by decide +kernel) _ h)

private def gen3 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 1, 0]⟩, ⟨1, ![1, 0, 0, 0, 0]⟩, ⟨1, ![1, 0, 0, 1, 0]⟩, ⟨-1, ![1, 1, 0, 0, 0]⟩, ⟨-1, ![1, 1, 0, 1, 0]⟩, ⟨1, ![2, 0, 0, 1, 0]⟩, ⟨-1, ![2, 1, 0, 0, 0]⟩]

private def embed3 : Fin 3 → Fin 5 := ![0, 1, 3]
private def div3 : List (Term 3) := [⟨1, ![0, 0, 0]⟩, ⟨1, ![0, 0, 1]⟩, ⟨1, ![1, 0, 0]⟩, ⟨1, ![1, 0, 1]⟩, ⟨-1, ![1, 1, 0]⟩, ⟨-1, ![1, 1, 1]⟩, ⟨1, ![2, 0, 1]⟩, ⟨-1, ![2, 1, 0]⟩]
private def co3 : List (Term 3) := [⟨1, ![0, 0, 0]⟩, ⟨1, ![0, 0, 1]⟩, ⟨1, ![0, 1, 0]⟩, ⟨1, ![0, 1, 1]⟩]

private theorem sign3 : PositiveOnBudget axes gen3 := by
  have h : PositiveOnBudget (TripleSectionData.axes 3) div3 :=
    SectionFactorBudget.positive_factor _ (TripleSectionData.terms 3) div3 co3
      (fun U => ThreeAxisBudget.evaluate_pos U 3) (by decide +kernel) (by decide +kernel)
  exact SectionEmbedding.positive_of_equal_table axes 2 gen3
    (SectionEmbedding.liftTable embed3 div3) (by decide +kernel)
    (SectionEmbedding.positive_lift 16 _ axes embed3 (by decide +kernel)
      (by decide +kernel) _ h)

private def gen4 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 1, 0]⟩, ⟨1, ![0, 0, 1, 0, 0]⟩, ⟨1, ![0, 0, 1, 1, 0]⟩, ⟨1, ![1, 0, 0, 0, 0]⟩, ⟨1, ![1, 0, 0, 1, 0]⟩, ⟨1, ![1, 0, 1, 0, 0]⟩, ⟨1, ![1, 0, 1, 1, 0]⟩, ⟨-1, ![1, 1, 0, 0, 0]⟩, ⟨-1, ![1, 1, 0, 1, 0]⟩, ⟨-1, ![1, 1, 1, 0, 0]⟩, ⟨-1, ![1, 1, 1, 1, 0]⟩, ⟨1, ![2, 0, 0, 1, 0]⟩, ⟨1, ![2, 0, 1, 0, 0]⟩, ⟨-2, ![2, 0, 1, 1, 0]⟩, ⟨-1, ![2, 1, 0, 0, 0]⟩, ⟨1, ![2, 1, 1, 1, 0]⟩]

private def embed4 : Fin 4 → Fin 5 := ![0, 1, 2, 3]
private def div4 : List (Term 4) := [⟨1, ![0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 1]⟩, ⟨1, ![0, 0, 1, 0]⟩, ⟨1, ![0, 0, 1, 1]⟩, ⟨1, ![1, 0, 0, 0]⟩, ⟨1, ![1, 0, 0, 1]⟩, ⟨1, ![1, 0, 1, 0]⟩, ⟨1, ![1, 0, 1, 1]⟩, ⟨-1, ![1, 1, 0, 0]⟩, ⟨-1, ![1, 1, 0, 1]⟩, ⟨-1, ![1, 1, 1, 0]⟩, ⟨-1, ![1, 1, 1, 1]⟩, ⟨1, ![2, 0, 0, 1]⟩, ⟨1, ![2, 0, 1, 0]⟩, ⟨-2, ![2, 0, 1, 1]⟩, ⟨-1, ![2, 1, 0, 0]⟩, ⟨1, ![2, 1, 1, 1]⟩]
private def co4 : List (Term 4) := [⟨1, ![0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 1]⟩, ⟨1, ![0, 0, 1, 0]⟩, ⟨1, ![0, 0, 1, 1]⟩, ⟨1, ![0, 1, 0, 0]⟩, ⟨1, ![0, 1, 0, 1]⟩, ⟨1, ![0, 1, 1, 0]⟩, ⟨1, ![0, 1, 1, 1]⟩]

private theorem sign4 : PositiveOnBudget axes gen4 := by
  have h : PositiveOnBudget (FourSectionData.axes 10) div4 :=
    SectionFactorBudget.positive_factor _ (FourSectionData.terms 10) div4 co4
      (fun U => NineMaximizers.evaluate_pos_table U 10) (by decide +kernel) (by decide +kernel)
  exact SectionEmbedding.positive_of_equal_table axes 2 gen4
    (SectionEmbedding.liftTable embed4 div4) (by decide +kernel)
    (SectionEmbedding.positive_lift 0 _ axes embed4 (by decide +kernel)
      (by decide +kernel) _ h)

private def gen5 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 0, 1]⟩, ⟨1, ![0, 1, 0, 0, 0]⟩, ⟨1, ![0, 1, 0, 0, 1]⟩, ⟨1, ![0, 2, 0, 0, 1]⟩, ⟨-1, ![1, 1, 0, 0, 0]⟩, ⟨-1, ![1, 1, 0, 0, 1]⟩, ⟨-1, ![1, 2, 0, 0, 0]⟩]

private def embed5 : Fin 3 → Fin 5 := ![1, 0, 4]
private def div5 : List (Term 3) := [⟨1, ![0, 0, 0]⟩, ⟨1, ![0, 0, 1]⟩, ⟨1, ![1, 0, 0]⟩, ⟨1, ![1, 0, 1]⟩, ⟨-1, ![1, 1, 0]⟩, ⟨-1, ![1, 1, 1]⟩, ⟨1, ![2, 0, 1]⟩, ⟨-1, ![2, 1, 0]⟩]
private def co5 : List (Term 3) := [⟨1, ![0, 0, 0]⟩, ⟨1, ![0, 0, 1]⟩, ⟨1, ![0, 1, 0]⟩, ⟨1, ![0, 1, 1]⟩]

private theorem sign5 : PositiveOnBudget axes gen5 := by
  have h : PositiveOnBudget (TripleSectionData.axes 3) div5 :=
    SectionFactorBudget.positive_factor _ (TripleSectionData.terms 3) div5 co5
      (fun U => ThreeAxisBudget.evaluate_pos U 3) (by decide +kernel) (by decide +kernel)
  exact SectionEmbedding.positive_of_equal_table axes 2 gen5
    (SectionEmbedding.liftTable embed5 div5) (by decide +kernel)
    (SectionEmbedding.positive_lift 2 _ axes embed5 (by decide +kernel)
      (by decide +kernel) _ h)

private def gen6 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 1, 0]⟩, ⟨1, ![0, 0, 1, 0, 0]⟩, ⟨1, ![0, 0, 1, 1, 0]⟩, ⟨1, ![1, 0, 0, 0, 0]⟩, ⟨1, ![1, 0, 0, 1, 0]⟩, ⟨1, ![1, 0, 1, 0, 0]⟩, ⟨1, ![1, 0, 1, 1, 0]⟩, ⟨1, ![2, 0, 0, 1, 0]⟩, ⟨1, ![2, 0, 1, 0, 0]⟩, ⟨-2, ![2, 0, 1, 1, 0]⟩]

private def embed6 : Fin 3 → Fin 5 := ![0, 2, 3]
private def div6 : List (Term 3) := [⟨1, ![0, 0, 0]⟩, ⟨1, ![0, 0, 1]⟩, ⟨1, ![0, 1, 0]⟩, ⟨1, ![0, 1, 1]⟩, ⟨1, ![1, 0, 0]⟩, ⟨1, ![1, 0, 1]⟩, ⟨1, ![1, 1, 0]⟩, ⟨1, ![1, 1, 1]⟩, ⟨1, ![2, 0, 1]⟩, ⟨1, ![2, 1, 0]⟩, ⟨-2, ![2, 1, 1]⟩]
private def co6 : List (Term 3) := [⟨1, ![0, 0, 0]⟩, ⟨1, ![0, 0, 1]⟩, ⟨1, ![0, 1, 0]⟩, ⟨1, ![0, 1, 1]⟩]

private theorem sign6 : PositiveOnBudget axes gen6 := by
  have h : PositiveOnBudget (TripleSectionData.axes 13) div6 :=
    SectionFactorBudget.positive_factor _ (TripleSectionData.terms 13) div6 co6
      (fun U => ThreeAxisBudget.evaluate_pos U 13) (by decide +kernel) (by decide +kernel)
  exact SectionEmbedding.positive_of_equal_table axes 2 gen6
    (SectionEmbedding.liftTable embed6 div6) (by decide +kernel)
    (SectionEmbedding.positive_lift 0 _ axes embed6 (by decide +kernel)
      (by decide +kernel) _ h)

private def gen7 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 0, 1]⟩, ⟨1, ![0, 0, 1, 0, 0]⟩, ⟨1, ![0, 0, 1, 0, 1]⟩, ⟨1, ![0, 1, 0, 0, 0]⟩, ⟨1, ![0, 1, 0, 0, 1]⟩, ⟨1, ![0, 1, 1, 0, 0]⟩, ⟨1, ![0, 1, 1, 0, 1]⟩, ⟨1, ![0, 2, 0, 0, 1]⟩, ⟨1, ![0, 2, 1, 0, 1]⟩, ⟨1, ![1, 0, 0, 0, 0]⟩, ⟨1, ![1, 0, 0, 0, 1]⟩, ⟨1, ![1, 0, 1, 0, 0]⟩, ⟨1, ![1, 0, 1, 0, 1]⟩, ⟨-1, ![1, 1, 1, 0, 1]⟩, ⟨-1, ![1, 2, 0, 0, 0]⟩, ⟨1, ![1, 2, 0, 0, 1]⟩, ⟨-1, ![1, 2, 1, 0, 0]⟩, ⟨1, ![2, 0, 1, 0, 0]⟩, ⟨1, ![2, 0, 1, 0, 1]⟩, ⟨-1, ![2, 1, 0, 0, 0]⟩, ⟨-1, ![2, 1, 0, 0, 1]⟩, ⟨1, ![2, 1, 1, 0, 0]⟩, ⟨-1, ![2, 2, 0, 0, 0]⟩]

private def embed7 : Fin 4 → Fin 5 := ![0, 1, 2, 4]
private def div7 : List (Term 4) := [⟨1, ![0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 1]⟩, ⟨1, ![0, 0, 1, 0]⟩, ⟨1, ![0, 0, 1, 1]⟩, ⟨1, ![0, 1, 0, 0]⟩, ⟨1, ![0, 1, 0, 1]⟩, ⟨1, ![0, 1, 1, 0]⟩, ⟨1, ![0, 1, 1, 1]⟩, ⟨1, ![0, 2, 0, 1]⟩, ⟨1, ![0, 2, 1, 1]⟩, ⟨1, ![1, 0, 0, 0]⟩, ⟨1, ![1, 0, 0, 1]⟩, ⟨1, ![1, 0, 1, 0]⟩, ⟨1, ![1, 0, 1, 1]⟩, ⟨-1, ![1, 1, 1, 1]⟩, ⟨-1, ![1, 2, 0, 0]⟩, ⟨1, ![1, 2, 0, 1]⟩, ⟨-1, ![1, 2, 1, 0]⟩, ⟨1, ![2, 0, 1, 0]⟩, ⟨1, ![2, 0, 1, 1]⟩, ⟨-1, ![2, 1, 0, 0]⟩, ⟨-1, ![2, 1, 0, 1]⟩, ⟨1, ![2, 1, 1, 0]⟩, ⟨-1, ![2, 2, 0, 0]⟩]
private def co7 : List (Term 4) := [⟨1, ![0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 1]⟩, ⟨1, ![0, 0, 1, 0]⟩, ⟨1, ![0, 0, 1, 1]⟩]

private theorem sign7 : PositiveOnBudget axes gen7 := by
  have h : PositiveOnBudget (FourSectionData.axes 11) div7 :=
    SectionFactorBudget.positive_factor _ (FourSectionData.terms 11) div7 co7
      (fun U => NineMaximizers.evaluate_pos_table U 11) (by decide +kernel) (by decide +kernel)
  exact SectionEmbedding.positive_of_equal_table axes 2 gen7
    (SectionEmbedding.liftTable embed7 div7) (by decide +kernel)
    (SectionEmbedding.positive_lift 0 _ axes embed7 (by decide +kernel)
      (by decide +kernel) _ h)

private def gen8 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 0, 1]⟩, ⟨1, ![0, 0, 0, 1, 0]⟩, ⟨1, ![0, 0, 0, 1, 1]⟩, ⟨1, ![0, 1, 0, 0, 0]⟩, ⟨1, ![0, 1, 0, 0, 1]⟩, ⟨1, ![0, 1, 0, 1, 0]⟩, ⟨1, ![0, 1, 0, 1, 1]⟩, ⟨1, ![0, 2, 0, 0, 1]⟩, ⟨1, ![0, 2, 0, 1, 1]⟩, ⟨1, ![1, 0, 0, 0, 0]⟩, ⟨1, ![1, 0, 0, 0, 1]⟩, ⟨1, ![1, 0, 0, 1, 0]⟩, ⟨1, ![1, 0, 0, 1, 1]⟩, ⟨-1, ![1, 1, 0, 1, 1]⟩, ⟨-1, ![1, 2, 0, 0, 0]⟩, ⟨1, ![1, 2, 0, 0, 1]⟩, ⟨-1, ![1, 2, 0, 1, 0]⟩, ⟨1, ![2, 0, 0, 1, 0]⟩, ⟨1, ![2, 0, 0, 1, 1]⟩, ⟨-1, ![2, 1, 0, 0, 0]⟩, ⟨-1, ![2, 1, 0, 0, 1]⟩, ⟨1, ![2, 1, 0, 1, 0]⟩, ⟨-1, ![2, 2, 0, 0, 0]⟩]

private def embed8 : Fin 4 → Fin 5 := ![1, 0, 4, 3]
private def div8 : List (Term 4) := [⟨1, ![0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 1]⟩, ⟨1, ![0, 0, 1, 0]⟩, ⟨1, ![0, 0, 1, 1]⟩, ⟨1, ![0, 1, 0, 0]⟩, ⟨1, ![0, 1, 0, 1]⟩, ⟨1, ![0, 1, 1, 0]⟩, ⟨1, ![0, 1, 1, 1]⟩, ⟨1, ![0, 2, 0, 1]⟩, ⟨1, ![0, 2, 1, 1]⟩, ⟨1, ![1, 0, 0, 0]⟩, ⟨1, ![1, 0, 0, 1]⟩, ⟨1, ![1, 0, 1, 0]⟩, ⟨1, ![1, 0, 1, 1]⟩, ⟨-1, ![1, 1, 1, 1]⟩, ⟨-1, ![1, 2, 0, 0]⟩, ⟨1, ![1, 2, 0, 1]⟩, ⟨-1, ![1, 2, 1, 0]⟩, ⟨1, ![2, 0, 1, 0]⟩, ⟨1, ![2, 0, 1, 1]⟩, ⟨-1, ![2, 1, 0, 0]⟩, ⟨-1, ![2, 1, 0, 1]⟩, ⟨1, ![2, 1, 1, 0]⟩, ⟨-1, ![2, 2, 0, 0]⟩]
private def co8 : List (Term 4) := [⟨1, ![0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 1]⟩, ⟨1, ![0, 0, 1, 0]⟩, ⟨1, ![0, 0, 1, 1]⟩]

private theorem sign8 : PositiveOnBudget axes gen8 := by
  have h : PositiveOnBudget (FourSectionData.axes 11) div8 :=
    SectionFactorBudget.positive_factor _ (FourSectionData.terms 11) div8 co8
      (fun U => NineMaximizers.evaluate_pos_table U 11) (by decide +kernel) (by decide +kernel)
  exact SectionEmbedding.positive_of_equal_table axes 2 gen8
    (SectionEmbedding.liftTable embed8 div8) (by decide +kernel)
    (SectionEmbedding.positive_lift 13 _ axes embed8 (by decide +kernel)
      (by decide +kernel) _ h)

private def gen : Fin 9 → List (Term 5) := ![gen0, gen1, gen2, gen3, gen4, gen5, gen6, gen7, gen8]

private theorem sign (k : Fin 9) : PositiveOnBudget axes (gen k) := by
  fin_cases k
  · exact sign0
  · exact sign1
  · exact sign2
  · exact sign3
  · exact sign4
  · exact sign5
  · exact sign6
  · exact sign7
  · exact sign8

private def fac0 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩, ⟨2, ![0, 0, 0, 0, 1]⟩, ⟨1, ![0, 0, 0, 0, 2]⟩, ⟨2, ![0, 0, 0, 1, 0]⟩, ⟨4, ![0, 0, 0, 1, 1]⟩, ⟨2, ![0, 0, 0, 1, 2]⟩, ⟨1, ![0, 0, 0, 2, 0]⟩, ⟨2, ![0, 0, 0, 2, 1]⟩, ⟨1, ![0, 0, 0, 2, 2]⟩, ⟨2, ![0, 0, 1, 0, 0]⟩, ⟨4, ![0, 0, 1, 0, 1]⟩, ⟨2, ![0, 0, 1, 0, 2]⟩, ⟨4, ![0, 0, 1, 1, 0]⟩, ⟨8, ![0, 0, 1, 1, 1]⟩, ⟨4, ![0, 0, 1, 1, 2]⟩, ⟨2, ![0, 0, 1, 2, 0]⟩, ⟨4, ![0, 0, 1, 2, 1]⟩, ⟨2, ![0, 0, 1, 2, 2]⟩, ⟨1, ![0, 0, 2, 0, 0]⟩, ⟨2, ![0, 0, 2, 0, 1]⟩, ⟨1, ![0, 0, 2, 0, 2]⟩, ⟨2, ![0, 0, 2, 1, 0]⟩, ⟨4, ![0, 0, 2, 1, 1]⟩, ⟨2, ![0, 0, 2, 1, 2]⟩, ⟨1, ![0, 0, 2, 2, 0]⟩, ⟨2, ![0, 0, 2, 2, 1]⟩, ⟨1, ![0, 0, 2, 2, 2]⟩, ⟨1, ![0, 1, 0, 0, 0]⟩, ⟨2, ![0, 1, 0, 0, 1]⟩, ⟨1, ![0, 1, 0, 0, 2]⟩, ⟨2, ![0, 1, 0, 1, 0]⟩, ⟨4, ![0, 1, 0, 1, 1]⟩, ⟨2, ![0, 1, 0, 1, 2]⟩, ⟨1, ![0, 1, 0, 2, 0]⟩, ⟨2, ![0, 1, 0, 2, 1]⟩, ⟨1, ![0, 1, 0, 2, 2]⟩, ⟨2, ![0, 1, 1, 0, 0]⟩, ⟨4, ![0, 1, 1, 0, 1]⟩, ⟨2, ![0, 1, 1, 0, 2]⟩, ⟨4, ![0, 1, 1, 1, 0]⟩, ⟨8, ![0, 1, 1, 1, 1]⟩, ⟨4, ![0, 1, 1, 1, 2]⟩, ⟨2, ![0, 1, 1, 2, 0]⟩, ⟨4, ![0, 1, 1, 2, 1]⟩, ⟨2, ![0, 1, 1, 2, 2]⟩, ⟨1, ![0, 1, 2, 0, 0]⟩, ⟨2, ![0, 1, 2, 0, 1]⟩, ⟨1, ![0, 1, 2, 0, 2]⟩, ⟨2, ![0, 1, 2, 1, 0]⟩, ⟨4, ![0, 1, 2, 1, 1]⟩, ⟨2, ![0, 1, 2, 1, 2]⟩, ⟨1, ![0, 1, 2, 2, 0]⟩, ⟨2, ![0, 1, 2, 2, 1]⟩, ⟨1, ![0, 1, 2, 2, 2]⟩, ⟨1, ![0, 2, 0, 0, 1]⟩, ⟨1, ![0, 2, 0, 0, 2]⟩, ⟨2, ![0, 2, 0, 1, 1]⟩, ⟨2, ![0, 2, 0, 1, 2]⟩, ⟨1, ![0, 2, 0, 2, 1]⟩, ⟨1, ![0, 2, 0, 2, 2]⟩, ⟨2, ![0, 2, 1, 0, 1]⟩, ⟨2, ![0, 2, 1, 0, 2]⟩, ⟨4, ![0, 2, 1, 1, 1]⟩, ⟨4, ![0, 2, 1, 1, 2]⟩, ⟨2, ![0, 2, 1, 2, 1]⟩, ⟨2, ![0, 2, 1, 2, 2]⟩, ⟨1, ![0, 2, 2, 0, 1]⟩, ⟨1, ![0, 2, 2, 0, 2]⟩, ⟨2, ![0, 2, 2, 1, 1]⟩, ⟨2, ![0, 2, 2, 1, 2]⟩, ⟨1, ![0, 2, 2, 2, 1]⟩, ⟨1, ![0, 2, 2, 2, 2]⟩, ⟨1, ![1, 0, 0, 0, 0]⟩, ⟨2, ![1, 0, 0, 0, 1]⟩, ⟨1, ![1, 0, 0, 0, 2]⟩, ⟨2, ![1, 0, 0, 1, 0]⟩, ⟨4, ![1, 0, 0, 1, 1]⟩, ⟨2, ![1, 0, 0, 1, 2]⟩, ⟨1, ![1, 0, 0, 2, 0]⟩, ⟨2, ![1, 0, 0, 2, 1]⟩, ⟨1, ![1, 0, 0, 2, 2]⟩, ⟨2, ![1, 0, 1, 0, 0]⟩, ⟨4, ![1, 0, 1, 0, 1]⟩, ⟨2, ![1, 0, 1, 0, 2]⟩, ⟨4, ![1, 0, 1, 1, 0]⟩, ⟨10, ![1, 0, 1, 1, 1]⟩, ⟨6, ![1, 0, 1, 1, 2]⟩, ⟨2, ![1, 0, 1, 2, 0]⟩, ⟨6, ![1, 0, 1, 2, 1]⟩, ⟨4, ![1, 0, 1, 2, 2]⟩, ⟨1, ![1, 0, 2, 0, 0]⟩, ⟨2, ![1, 0, 2, 0, 1]⟩, ⟨1, ![1, 0, 2, 0, 2]⟩, ⟨2, ![1, 0, 2, 1, 0]⟩, ⟨6, ![1, 0, 2, 1, 1]⟩, ⟨4, ![1, 0, 2, 1, 2]⟩, ⟨1, ![1, 0, 2, 2, 0]⟩, ⟨4, ![1, 0, 2, 2, 1]⟩, ⟨3, ![1, 0, 2, 2, 2]⟩, ⟨-1, ![1, 1, 0, 1, 1]⟩, ⟨-1, ![1, 1, 0, 1, 2]⟩, ⟨-1, ![1, 1, 0, 2, 1]⟩, ⟨-1, ![1, 1, 0, 2, 2]⟩, ⟨-1, ![1, 1, 1, 0, 1]⟩, ⟨-1, ![1, 1, 1, 0, 2]⟩, ⟨-2, ![1, 1, 1, 1, 1]⟩, ⟨-2, ![1, 1, 1, 1, 2]⟩, ⟨-1, ![1, 1, 1, 2, 1]⟩, ⟨-1, ![1, 1, 1, 2, 2]⟩, ⟨-1, ![1, 1, 2, 0, 1]⟩, ⟨-1, ![1, 1, 2, 0, 2]⟩, ⟨-1, ![1, 1, 2, 1, 1]⟩, ⟨-1, ![1, 1, 2, 1, 2]⟩, ⟨-1, ![1, 2, 0, 0, 0]⟩, ⟨1, ![1, 2, 0, 0, 2]⟩, ⟨-2, ![1, 2, 0, 1, 0]⟩, ⟨-1, ![1, 2, 0, 1, 1]⟩, ⟨1, ![1, 2, 0, 1, 2]⟩, ⟨-1, ![1, 2, 0, 2, 0]⟩, ⟨-1, ![1, 2, 0, 2, 1]⟩, ⟨-2, ![1, 2, 1, 0, 0]⟩, ⟨-1, ![1, 2, 1, 0, 1]⟩, ⟨1, ![1, 2, 1, 0, 2]⟩, ⟨-4, ![1, 2, 1, 1, 0]⟩, ⟨-4, ![1, 2, 1, 1, 1]⟩, ⟨1, ![1, 2, 1, 1, 2]⟩, ⟨-2, ![1, 2, 1, 2, 0]⟩, ⟨-3, ![1, 2, 1, 2, 1]⟩, ⟨-1, ![1, 2, 2, 0, 0]⟩, ⟨-1, ![1, 2, 2, 0, 1]⟩, ⟨-2, ![1, 2, 2, 1, 0]⟩, ⟨-3, ![1, 2, 2, 1, 1]⟩, ⟨-1, ![1, 2, 2, 2, 0]⟩, ⟨-2, ![1, 2, 2, 2, 1]⟩, ⟨1, ![2, 0, 0, 1, 0]⟩, ⟨2, ![2, 0, 0, 1, 1]⟩, ⟨1, ![2, 0, 0, 1, 2]⟩, ⟨1, ![2, 0, 0, 2, 0]⟩, ⟨2, ![2, 0, 0, 2, 1]⟩, ⟨1, ![2, 0, 0, 2, 2]⟩, ⟨1, ![2, 0, 1, 0, 0]⟩, ⟨2, ![2, 0, 1, 0, 1]⟩, ⟨1, ![2, 0, 1, 0, 2]⟩, ⟨1, ![2, 0, 1, 1, 1]⟩, ⟨1, ![2, 0, 1, 1, 2]⟩, ⟨-1, ![2, 0, 1, 2, 0]⟩, ⟨-1, ![2, 0, 1, 2, 1]⟩, ⟨1, ![2, 0, 2, 0, 0]⟩, ⟨2, ![2, 0, 2, 0, 1]⟩, ⟨1, ![2, 0, 2, 0, 2]⟩, ⟨-1, ![2, 0, 2, 1, 0]⟩, ⟨-1, ![2, 0, 2, 1, 1]⟩, ⟨-2, ![2, 0, 2, 2, 0]⟩, ⟨-3, ![2, 0, 2, 2, 1]⟩, ⟨-1, ![2, 1, 0, 0, 0]⟩, ⟨-2, ![2, 1, 0, 0, 1]⟩, ⟨-1, ![2, 1, 0, 0, 2]⟩, ⟨-1, ![2, 1, 0, 1, 1]⟩, ⟨-1, ![2, 1, 0, 1, 2]⟩, ⟨1, ![2, 1, 0, 2, 0]⟩, ⟨1, ![2, 1, 0, 2, 1]⟩, ⟨-1, ![2, 1, 1, 0, 1]⟩, ⟨-1, ![2, 1, 1, 0, 2]⟩, ⟨1, ![2, 1, 1, 2, 1]⟩, ⟨1, ![2, 1, 2, 0, 0]⟩, ⟨1, ![2, 1, 2, 0, 1]⟩, ⟨1, ![2, 1, 2, 1, 1]⟩, ⟨-1, ![2, 1, 2, 2, 0]⟩, ⟨-1, ![2, 2, 0, 0, 0]⟩, ⟨-1, ![2, 2, 0, 0, 1]⟩, ⟨-1, ![2, 2, 0, 1, 0]⟩, ⟨-1, ![2, 2, 0, 1, 1]⟩, ⟨-1, ![2, 2, 1, 0, 0]⟩, ⟨-1, ![2, 2, 1, 0, 1]⟩, ⟨-1, ![2, 2, 1, 1, 1]⟩, ⟨1, ![2, 2, 1, 2, 0]⟩, ⟨1, ![2, 2, 2, 1, 0]⟩, ⟨1, ![2, 2, 2, 2, 0]⟩]

private def rem0 : List (Term 5) := [⟨1970, ![0, 0, 0, 0, 1]⟩, ⟨640, ![0, 0, 0, 0, 2]⟩, ⟨3343, ![0, 0, 0, 1, 1]⟩, ⟨1362, ![0, 0, 0, 1, 2]⟩, ⟨3577, ![0, 0, 1, 0, 1]⟩, ⟨1518, ![0, 0, 1, 0, 2]⟩, ⟨6250, ![0, 0, 1, 1, 1]⟩, ⟨5520, ![0, 0, 1, 1, 2]⟩, ⟨1470, ![0, 0, 1, 2, 1]⟩, ⟨2760, ![0, 0, 1, 2, 2]⟩, ⟨690, ![0, 0, 2, 1, 1]⟩, ⟨2760, ![0, 0, 2, 1, 2]⟩, ⟨1380, ![0, 0, 2, 2, 1]⟩, ⟨2760, ![0, 0, 2, 2, 2]⟩, ⟨3775, ![0, 1, 0, 0, 1]⟩, ⟨1280, ![0, 1, 0, 0, 2]⟩, ⟨8280, ![0, 1, 0, 1, 1]⟩, ⟨3343, ![0, 1, 0, 1, 2]⟩, ⟨2760, ![0, 1, 0, 2, 1]⟩, ⟨690, ![0, 1, 0, 2, 2]⟩, ⟨8280, ![0, 1, 1, 0, 1]⟩, ⟨3577, ![0, 1, 1, 0, 2]⟩, ⟨11040, ![0, 1, 1, 1, 1]⟩, ⟨8320, ![0, 1, 1, 1, 2]⟩, ⟨2760, ![0, 1, 1, 2, 1]⟩, ⟨3540, ![0, 1, 1, 2, 2]⟩, ⟨2760, ![0, 1, 2, 0, 1]⟩, ⟨690, ![0, 1, 2, 0, 2]⟩, ⟨2760, ![0, 1, 2, 1, 1]⟩, ⟨2760, ![0, 1, 2, 1, 2]⟩, ⟨2760, ![0, 1, 2, 2, 2]⟩, ⟨2760, ![0, 2, 0, 0, 1]⟩, ⟨1280, ![0, 2, 0, 0, 2]⟩, ⟨5520, ![0, 2, 0, 1, 1]⟩, ⟨3343, ![0, 2, 0, 1, 2]⟩, ⟨2760, ![0, 2, 0, 2, 1]⟩, ⟨690, ![0, 2, 0, 2, 2]⟩, ⟨5520, ![0, 2, 1, 0, 1]⟩, ⟨3577, ![0, 2, 1, 0, 2]⟩, ⟨11040, ![0, 2, 1, 1, 1]⟩, ⟨8320, ![0, 2, 1, 1, 2]⟩, ⟨5520, ![0, 2, 1, 2, 1]⟩, ⟨3540, ![0, 2, 1, 2, 2]⟩, ⟨2760, ![0, 2, 2, 0, 1]⟩, ⟨690, ![0, 2, 2, 0, 2]⟩, ⟨5520, ![0, 2, 2, 1, 1]⟩, ⟨2760, ![0, 2, 2, 1, 2]⟩, ⟨2760, ![0, 2, 2, 2, 1]⟩, ⟨2760, ![0, 2, 2, 2, 2]⟩, ⟨3343, ![1, 0, 0, 1, 1]⟩, ⟨1362, ![1, 0, 0, 1, 2]⟩, ⟨672, ![1, 0, 0, 2, 1]⟩, ⟨672, ![1, 0, 0, 2, 2]⟩, ⟨3577, ![1, 0, 1, 0, 1]⟩, ⟨1518, ![1, 0, 1, 0, 2]⟩, ⟨12080, ![1, 0, 1, 1, 1]⟩, ⟨13760, ![1, 0, 1, 1, 2]⟩, ⟨8970, ![1, 0, 1, 2, 1]⟩, ⟨10000, ![1, 0, 1, 2, 2]⟩, ⟨828, ![1, 0, 2, 0, 1]⟩, ⟨828, ![1, 0, 2, 0, 2]⟩, ⟨8970, ![1, 0, 2, 1, 1]⟩, ⟨11040, ![1, 0, 2, 1, 2]⟩, ⟨6900, ![1, 0, 2, 2, 1]⟩, ⟨8280, ![1, 0, 2, 2, 2]⟩, ⟨790, ![1, 1, 0, 0, 1]⟩, ⟨89, ![1, 1, 0, 1, 1]⟩, ⟨11, ![1, 1, 1, 0, 1]⟩, ⟨1745, ![1, 2, 0, 0, 1]⟩, ⟨640, ![1, 2, 0, 0, 2]⟩, ⟨1362, ![1, 2, 0, 1, 2]⟩, ⟨1518, ![1, 2, 1, 0, 2]⟩, ⟨2760, ![1, 2, 1, 1, 2]⟩, ⟨2671, ![2, 0, 0, 1, 1]⟩, ⟨1362, ![2, 0, 0, 1, 2]⟩, ⟨672, ![2, 0, 0, 2, 1]⟩, ⟨672, ![2, 0, 0, 2, 2]⟩, ⟨2749, ![2, 0, 1, 0, 1]⟩, ⟨1518, ![2, 0, 1, 0, 2]⟩, ⟨2040, ![2, 0, 1, 1, 2]⟩, ⟨828, ![2, 0, 2, 0, 1]⟩, ⟨828, ![2, 0, 2, 0, 2]⟩, ⟨1044, ![2, 1, 0, 2, 1]⟩, ⟨966, ![2, 1, 2, 0, 1]⟩]
private def pieces0 : List (Term 5 × Fin 9) := [  (⟨372, ![0, 1, 0, 2, 1]⟩, 1),
  (⟨4815, ![0, 1, 1, 1, 1]⟩, 1),
  (⟨4992, ![0, 1, 1, 2, 1]⟩, 1),
  (⟨138, ![0, 1, 2, 0, 1]⟩, 1),
  (⟨3588, ![0, 1, 2, 1, 1]⟩, 1),
  (⟨5520, ![0, 1, 2, 2, 1]⟩, 1),
  (⟨1330, ![1, 0, 0, 0, 1]⟩, 1),
  (⟨2410, ![1, 0, 1, 1, 1]⟩, 1),
  (⟨260, ![1, 0, 1, 2, 2]⟩, 1),
  (⟨375, ![1, 1, 0, 0, 1]⟩, 1),
  (⟨1044, ![1, 1, 0, 1, 1]⟩, 1),
  (⟨966, ![1, 1, 1, 0, 1]⟩, 1),
  (⟨655, ![1, 1, 1, 1, 1]⟩, 1),
  (⟨318, ![1, 1, 1, 2, 1]⟩, 1),
  (⟨552, ![1, 1, 2, 1, 1]⟩, 1),
  (⟨21, ![0, 0, 0, 0, 2]⟩, 2),
  (⟨672, ![0, 0, 0, 1, 2]⟩, 2),
  (⟨690, ![0, 0, 1, 0, 2]⟩, 2),
  (⟨1380, ![0, 1, 1, 1, 1]⟩, 2),
  (⟨99, ![0, 0, 0, 0, 2]⟩, 3),
  (⟨430, ![0, 0, 0, 1, 2]⟩, 3),
  (⟨828, ![0, 0, 1, 0, 2]⟩, 3),
  (⟨520, ![0, 0, 1, 1, 2]⟩, 3),
  (⟨990, ![0, 1, 1, 1, 1]⟩, 3),
  (⟨672, ![0, 0, 0, 2, 1]⟩, 5),
  (⟨2720, ![0, 0, 1, 1, 1]⟩, 5),
  (⟨1980, ![0, 0, 1, 2, 1]⟩, 5),
  (⟨828, ![0, 0, 2, 0, 1]⟩, 5),
  (⟨2760, ![0, 0, 2, 1, 1]⟩, 5),
  (⟨640, ![1, 0, 0, 0, 1]⟩, 5),
  (⟨1044, ![0, 0, 0, 1, 1]⟩, 6),
  (⟨966, ![0, 0, 1, 0, 1]⟩, 6),
  (⟨4140, ![0, 0, 1, 1, 1]⟩, 6),
  (⟨2070, ![0, 0, 0, 0, 1]⟩, 4),
  (⟨520, ![0, 0, 0, 0, 2]⟩, 4),
  (⟨2760, ![0, 0, 0, 1, 0]⟩, 4),
  (⟨2406, ![0, 0, 0, 1, 1]⟩, 4),
  (⟨260, ![0, 0, 0, 1, 2]⟩, 4),
  (⟨2760, ![0, 0, 1, 0, 0]⟩, 4),
  (⟨2484, ![0, 0, 1, 0, 1]⟩, 4),
  (⟨2760, ![0, 0, 1, 1, 0]⟩, 4),
  (⟨2760, ![0, 1, 0, 0, 0]⟩, 4),
  (⟨265, ![0, 1, 0, 0, 1]⟩, 4),
  (⟨2760, ![0, 1, 0, 1, 0]⟩, 4),
  (⟨318, ![0, 1, 0, 1, 1]⟩, 4),
  (⟨2760, ![0, 1, 1, 0, 0]⟩, 4),
  (⟨552, ![0, 1, 1, 0, 1]⟩, 4),
  (⟨2760, ![0, 1, 1, 1, 0]⟩, 4),
  (⟨701, ![0, 0, 0, 0, 1]⟩, 7),
  (⟨1242, ![0, 0, 1, 0, 1]⟩, 7),
  (⟨779, ![0, 0, 0, 0, 1]⟩, 8),
  (⟨1398, ![0, 0, 0, 1, 1]⟩, 8)]

private theorem factorPos0 : PositiveOnBudget axes fac0 :=
  SectionCombination.positive_of_check axes 2 2760 2760 fac0 gen 4
    rem0 pieces0 (by decide +kernel) (sign _) (fun p _ => sign p.2)

theorem evaluate_pos : PositiveOnBudget axes (FiveSectionData.terms 26) := by
  apply SectionFactorBudget.positive_product _ _ [fac0] (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  exact hf ▸ factorPos0

end Row6

namespace Row7

private abbrev axes := FiveSectionData.axes 30

private def gen0 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩]

private theorem sign0 : PositiveOnBudget axes gen0 := fun _ x hx _ =>
  SectionSupportTable.positive_of_coefficients _ (by decide +kernel) x hx

private def gen1 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 0, 1]⟩, ⟨1, ![0, 1, 0, 0, 0]⟩, ⟨1, ![1, 0, 0, 0, 0]⟩, ⟨1, ![1, 0, 0, 0, 1]⟩, ⟨1, ![1, 1, 0, 0, 0]⟩, ⟨-1, ![1, 1, 0, 0, 1]⟩, ⟨1, ![2, 0, 0, 0, 1]⟩]

private def embed1 : Fin 3 → Fin 5 := ![0, 1, 4]
private def div1 : List (Term 3) := [⟨1, ![0, 0, 0]⟩, ⟨1, ![0, 0, 1]⟩, ⟨1, ![0, 1, 0]⟩, ⟨1, ![1, 0, 0]⟩, ⟨1, ![1, 0, 1]⟩, ⟨1, ![1, 1, 0]⟩, ⟨-1, ![1, 1, 1]⟩, ⟨1, ![2, 0, 1]⟩]
private def co1 : List (Term 3) := [⟨1, ![0, 0, 0]⟩, ⟨1, ![0, 0, 1]⟩, ⟨2, ![0, 1, 0]⟩, ⟨1, ![0, 1, 1]⟩, ⟨1, ![0, 2, 0]⟩]

private theorem sign1 : PositiveOnBudget axes gen1 := by
  have h : PositiveOnBudget (TripleSectionData.axes 8) div1 :=
    SectionFactorBudget.positive_factor _ (TripleSectionData.terms 8) div1 co1
      (fun U => ThreeAxisBudget.evaluate_pos U 8) (by decide +kernel) (by decide +kernel)
  exact SectionEmbedding.positive_of_equal_table axes 2 gen1
    (SectionEmbedding.liftTable embed1 div1) (by decide +kernel)
    (SectionEmbedding.positive_lift 0 _ axes embed1 (by decide +kernel)
      (by decide +kernel) _ h)

private def gen2 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 0, 1]⟩, ⟨1, ![0, 0, 1, 0, 0]⟩, ⟨1, ![1, 0, 0, 0, 0]⟩, ⟨1, ![1, 0, 0, 0, 1]⟩, ⟨1, ![1, 0, 1, 0, 0]⟩, ⟨-1, ![1, 0, 1, 0, 1]⟩, ⟨1, ![2, 0, 0, 0, 1]⟩]

private def embed2 : Fin 3 → Fin 5 := ![0, 2, 4]
private def div2 : List (Term 3) := [⟨1, ![0, 0, 0]⟩, ⟨1, ![0, 0, 1]⟩, ⟨1, ![0, 1, 0]⟩, ⟨1, ![1, 0, 0]⟩, ⟨1, ![1, 0, 1]⟩, ⟨1, ![1, 1, 0]⟩, ⟨-1, ![1, 1, 1]⟩, ⟨1, ![2, 0, 1]⟩]
private def co2 : List (Term 3) := [⟨1, ![0, 0, 0]⟩, ⟨1, ![0, 0, 1]⟩, ⟨2, ![0, 1, 0]⟩, ⟨1, ![0, 1, 1]⟩, ⟨1, ![0, 2, 0]⟩]

private theorem sign2 : PositiveOnBudget axes gen2 := by
  have h : PositiveOnBudget (TripleSectionData.axes 8) div2 :=
    SectionFactorBudget.positive_factor _ (TripleSectionData.terms 8) div2 co2
      (fun U => ThreeAxisBudget.evaluate_pos U 8) (by decide +kernel) (by decide +kernel)
  exact SectionEmbedding.positive_of_equal_table axes 2 gen2
    (SectionEmbedding.liftTable embed2 div2) (by decide +kernel)
    (SectionEmbedding.positive_lift 6 _ axes embed2 (by decide +kernel)
      (by decide +kernel) _ h)

private def gen3 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 0, 1]⟩, ⟨1, ![0, 0, 1, 0, 0]⟩, ⟨1, ![0, 1, 0, 0, 0]⟩, ⟨1, ![0, 1, 1, 0, 0]⟩, ⟨-1, ![0, 1, 1, 0, 1]⟩]

private def embed3 : Fin 3 → Fin 5 := ![1, 2, 4]
private def div3 : List (Term 3) := [⟨1, ![0, 0, 0]⟩, ⟨1, ![0, 0, 1]⟩, ⟨1, ![0, 1, 0]⟩, ⟨1, ![1, 0, 0]⟩, ⟨1, ![1, 1, 0]⟩, ⟨-1, ![1, 1, 1]⟩]
private def co3 : List (Term 3) := [⟨1, ![0, 0, 0]⟩, ⟨1, ![0, 0, 1]⟩, ⟨2, ![0, 1, 0]⟩, ⟨1, ![0, 1, 1]⟩, ⟨1, ![0, 2, 0]⟩, ⟨2, ![1, 0, 0]⟩, ⟨1, ![1, 0, 1]⟩, ⟨4, ![1, 1, 0]⟩, ⟨1, ![1, 1, 1]⟩, ⟨2, ![1, 2, 0]⟩, ⟨1, ![2, 0, 0]⟩, ⟨2, ![2, 1, 0]⟩, ⟨1, ![2, 2, 0]⟩]

private theorem sign3 : PositiveOnBudget axes gen3 := by
  have h : PositiveOnBudget (TripleSectionData.axes 15) div3 :=
    SectionFactorBudget.positive_factor _ (TripleSectionData.terms 15) div3 co3
      (fun U => ThreeAxisBudget.evaluate_pos U 15) (by decide +kernel) (by decide +kernel)
  exact SectionEmbedding.positive_of_equal_table axes 1 gen3
    (SectionEmbedding.liftTable embed3 div3) (by decide +kernel)
    (SectionEmbedding.positive_lift 0 _ axes embed3 (by decide +kernel)
      (by decide +kernel) _ h)

private def gen4 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩, ⟨2, ![0, 0, 0, 0, 1]⟩, ⟨1, ![0, 0, 0, 0, 2]⟩, ⟨2, ![0, 0, 1, 0, 0]⟩, ⟨2, ![0, 0, 1, 0, 1]⟩, ⟨1, ![0, 0, 2, 0, 0]⟩, ⟨2, ![0, 1, 0, 0, 0]⟩, ⟨2, ![0, 1, 0, 0, 1]⟩, ⟨4, ![0, 1, 1, 0, 0]⟩, ⟨1, ![0, 1, 1, 0, 1]⟩, ⟨-1, ![0, 1, 1, 0, 2]⟩, ⟨2, ![0, 1, 2, 0, 0]⟩, ⟨-1, ![0, 1, 2, 0, 1]⟩, ⟨1, ![0, 2, 0, 0, 0]⟩, ⟨2, ![0, 2, 1, 0, 0]⟩, ⟨-1, ![0, 2, 1, 0, 1]⟩, ⟨1, ![0, 2, 2, 0, 0]⟩, ⟨-1, ![0, 2, 2, 0, 1]⟩, ⟨1, ![1, 0, 0, 0, 0]⟩, ⟨2, ![1, 0, 0, 0, 1]⟩, ⟨1, ![1, 0, 0, 0, 2]⟩, ⟨2, ![1, 0, 1, 0, 0]⟩, ⟨1, ![1, 0, 1, 0, 1]⟩, ⟨-1, ![1, 0, 1, 0, 2]⟩, ⟨1, ![1, 0, 2, 0, 0]⟩, ⟨-1, ![1, 0, 2, 0, 1]⟩, ⟨2, ![1, 1, 0, 0, 0]⟩, ⟨1, ![1, 1, 0, 0, 1]⟩, ⟨-1, ![1, 1, 0, 0, 2]⟩, ⟨3, ![1, 1, 1, 0, 0]⟩, ⟨1, ![1, 1, 1, 0, 2]⟩, ⟨1, ![1, 1, 2, 0, 0]⟩, ⟨-1, ![1, 1, 2, 0, 1]⟩, ⟨1, ![1, 2, 0, 0, 0]⟩, ⟨-1, ![1, 2, 0, 0, 1]⟩, ⟨1, ![1, 2, 1, 0, 0]⟩, ⟨-1, ![1, 2, 1, 0, 1]⟩, ⟨1, ![2, 0, 0, 0, 1]⟩, ⟨1, ![2, 0, 0, 0, 2]⟩, ⟨1, ![2, 0, 1, 0, 1]⟩, ⟨1, ![2, 1, 0, 0, 1]⟩, ⟨1, ![2, 1, 1, 0, 1]⟩, ⟨-1, ![2, 1, 1, 0, 2]⟩]

private def embed4 : Fin 4 → Fin 5 := ![0, 1, 2, 4]
private def div4 : List (Term 4) := [⟨1, ![0, 0, 0, 0]⟩, ⟨2, ![0, 0, 0, 1]⟩, ⟨1, ![0, 0, 0, 2]⟩, ⟨2, ![0, 0, 1, 0]⟩, ⟨2, ![0, 0, 1, 1]⟩, ⟨1, ![0, 0, 2, 0]⟩, ⟨2, ![0, 1, 0, 0]⟩, ⟨2, ![0, 1, 0, 1]⟩, ⟨4, ![0, 1, 1, 0]⟩, ⟨1, ![0, 1, 1, 1]⟩, ⟨-1, ![0, 1, 1, 2]⟩, ⟨2, ![0, 1, 2, 0]⟩, ⟨-1, ![0, 1, 2, 1]⟩, ⟨1, ![0, 2, 0, 0]⟩, ⟨2, ![0, 2, 1, 0]⟩, ⟨-1, ![0, 2, 1, 1]⟩, ⟨1, ![0, 2, 2, 0]⟩, ⟨-1, ![0, 2, 2, 1]⟩, ⟨1, ![1, 0, 0, 0]⟩, ⟨2, ![1, 0, 0, 1]⟩, ⟨1, ![1, 0, 0, 2]⟩, ⟨2, ![1, 0, 1, 0]⟩, ⟨1, ![1, 0, 1, 1]⟩, ⟨-1, ![1, 0, 1, 2]⟩, ⟨1, ![1, 0, 2, 0]⟩, ⟨-1, ![1, 0, 2, 1]⟩, ⟨2, ![1, 1, 0, 0]⟩, ⟨1, ![1, 1, 0, 1]⟩, ⟨-1, ![1, 1, 0, 2]⟩, ⟨3, ![1, 1, 1, 0]⟩, ⟨1, ![1, 1, 1, 2]⟩, ⟨1, ![1, 1, 2, 0]⟩, ⟨-1, ![1, 1, 2, 1]⟩, ⟨1, ![1, 2, 0, 0]⟩, ⟨-1, ![1, 2, 0, 1]⟩, ⟨1, ![1, 2, 1, 0]⟩, ⟨-1, ![1, 2, 1, 1]⟩, ⟨1, ![2, 0, 0, 1]⟩, ⟨1, ![2, 0, 0, 2]⟩, ⟨1, ![2, 0, 1, 1]⟩, ⟨1, ![2, 1, 0, 1]⟩, ⟨1, ![2, 1, 1, 1]⟩, ⟨-1, ![2, 1, 1, 2]⟩]
private def co4 : List (Term 4) := [⟨1, ![0, 0, 0, 0]⟩, ⟨1, ![0, 0, 1, 0]⟩, ⟨1, ![0, 1, 0, 0]⟩, ⟨1, ![0, 1, 1, 0]⟩]

private theorem sign4 : PositiveOnBudget axes gen4 := by
  have h : PositiveOnBudget (FourSectionData.axes 14) div4 :=
    SectionFactorBudget.positive_factor _ (FourSectionData.terms 14) div4 co4
      (fun U => NineMaximizers.evaluate_pos_table U 14) (by decide +kernel) (by decide +kernel)
  exact SectionEmbedding.positive_of_equal_table axes 2 gen4
    (SectionEmbedding.liftTable embed4 div4) (by decide +kernel)
    (SectionEmbedding.positive_lift 0 _ axes embed4 (by decide +kernel)
      (by decide +kernel) _ h)

private def gen : Fin 5 → List (Term 5) := ![gen0, gen1, gen2, gen3, gen4]

private theorem sign (k : Fin 5) : PositiveOnBudget axes (gen k) := by
  fin_cases k
  · exact sign0
  · exact sign1
  · exact sign2
  · exact sign3
  · exact sign4

private def fac0 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩, ⟨1, ![0, 0, 0, 1, 0]⟩]

private theorem factorPos0 : PositiveOnBudget axes fac0 := fun _ x hx _ =>
  SectionSupportTable.positive_of_coefficients _ (by decide +kernel) x hx

private def fac1 : List (Term 5) := [⟨1, ![0, 0, 0, 0, 0]⟩, ⟨2, ![0, 0, 0, 0, 1]⟩, ⟨1, ![0, 0, 0, 0, 2]⟩, ⟨2, ![0, 0, 0, 1, 0]⟩, ⟨4, ![0, 0, 0, 1, 1]⟩, ⟨2, ![0, 0, 0, 1, 2]⟩, ⟨1, ![0, 0, 0, 2, 0]⟩, ⟨2, ![0, 0, 0, 2, 1]⟩, ⟨1, ![0, 0, 0, 2, 2]⟩, ⟨3, ![0, 0, 1, 0, 0]⟩, ⟨4, ![0, 0, 1, 0, 1]⟩, ⟨1, ![0, 0, 1, 0, 2]⟩, ⟨6, ![0, 0, 1, 1, 0]⟩, ⟨8, ![0, 0, 1, 1, 1]⟩, ⟨2, ![0, 0, 1, 1, 2]⟩, ⟨3, ![0, 0, 1, 2, 0]⟩, ⟨4, ![0, 0, 1, 2, 1]⟩, ⟨1, ![0, 0, 1, 2, 2]⟩, ⟨3, ![0, 0, 2, 0, 0]⟩, ⟨2, ![0, 0, 2, 0, 1]⟩, ⟨6, ![0, 0, 2, 1, 0]⟩, ⟨4, ![0, 0, 2, 1, 1]⟩, ⟨3, ![0, 0, 2, 2, 0]⟩, ⟨2, ![0, 0, 2, 2, 1]⟩, ⟨1, ![0, 0, 3, 0, 0]⟩, ⟨2, ![0, 0, 3, 1, 0]⟩, ⟨1, ![0, 0, 3, 2, 0]⟩, ⟨3, ![0, 1, 0, 0, 0]⟩, ⟨4, ![0, 1, 0, 0, 1]⟩, ⟨1, ![0, 1, 0, 0, 2]⟩, ⟨6, ![0, 1, 0, 1, 0]⟩, ⟨8, ![0, 1, 0, 1, 1]⟩, ⟨2, ![0, 1, 0, 1, 2]⟩, ⟨3, ![0, 1, 0, 2, 0]⟩, ⟨4, ![0, 1, 0, 2, 1]⟩, ⟨1, ![0, 1, 0, 2, 2]⟩, ⟨9, ![0, 1, 1, 0, 0]⟩, ⟨7, ![0, 1, 1, 0, 1]⟩, ⟨18, ![0, 1, 1, 1, 0]⟩, ⟨15, ![0, 1, 1, 1, 1]⟩, ⟨1, ![0, 1, 1, 1, 2]⟩, ⟨9, ![0, 1, 1, 2, 0]⟩, ⟨8, ![0, 1, 1, 2, 1]⟩, ⟨1, ![0, 1, 1, 2, 2]⟩, ⟨9, ![0, 1, 2, 0, 0]⟩, ⟨2, ![0, 1, 2, 0, 1]⟩, ⟨-1, ![0, 1, 2, 0, 2]⟩, ⟨18, ![0, 1, 2, 1, 0]⟩, ⟨6, ![0, 1, 2, 1, 1]⟩, ⟨-1, ![0, 1, 2, 1, 2]⟩, ⟨9, ![0, 1, 2, 2, 0]⟩, ⟨4, ![0, 1, 2, 2, 1]⟩, ⟨3, ![0, 1, 3, 0, 0]⟩, ⟨-1, ![0, 1, 3, 0, 1]⟩, ⟨6, ![0, 1, 3, 1, 0]⟩, ⟨-1, ![0, 1, 3, 1, 1]⟩, ⟨3, ![0, 1, 3, 2, 0]⟩, ⟨3, ![0, 2, 0, 0, 0]⟩, ⟨2, ![0, 2, 0, 0, 1]⟩, ⟨6, ![0, 2, 0, 1, 0]⟩, ⟨4, ![0, 2, 0, 1, 1]⟩, ⟨3, ![0, 2, 0, 2, 0]⟩, ⟨2, ![0, 2, 0, 2, 1]⟩, ⟨9, ![0, 2, 1, 0, 0]⟩, ⟨2, ![0, 2, 1, 0, 1]⟩, ⟨-1, ![0, 2, 1, 0, 2]⟩, ⟨18, ![0, 2, 1, 1, 0]⟩, ⟨6, ![0, 2, 1, 1, 1]⟩, ⟨-1, ![0, 2, 1, 1, 2]⟩, ⟨9, ![0, 2, 1, 2, 0]⟩, ⟨4, ![0, 2, 1, 2, 1]⟩, ⟨9, ![0, 2, 2, 0, 0]⟩, ⟨-2, ![0, 2, 2, 0, 1]⟩, ⟨-1, ![0, 2, 2, 0, 2]⟩, ⟨18, ![0, 2, 2, 1, 0]⟩, ⟨-1, ![0, 2, 2, 1, 2]⟩, ⟨9, ![0, 2, 2, 2, 0]⟩, ⟨2, ![0, 2, 2, 2, 1]⟩, ⟨3, ![0, 2, 3, 0, 0]⟩, ⟨-2, ![0, 2, 3, 0, 1]⟩, ⟨6, ![0, 2, 3, 1, 0]⟩, ⟨-2, ![0, 2, 3, 1, 1]⟩, ⟨3, ![0, 2, 3, 2, 0]⟩, ⟨1, ![0, 3, 0, 0, 0]⟩, ⟨2, ![0, 3, 0, 1, 0]⟩, ⟨1, ![0, 3, 0, 2, 0]⟩, ⟨3, ![0, 3, 1, 0, 0]⟩, ⟨-1, ![0, 3, 1, 0, 1]⟩, ⟨6, ![0, 3, 1, 1, 0]⟩, ⟨-1, ![0, 3, 1, 1, 1]⟩, ⟨3, ![0, 3, 1, 2, 0]⟩, ⟨3, ![0, 3, 2, 0, 0]⟩, ⟨-2, ![0, 3, 2, 0, 1]⟩, ⟨6, ![0, 3, 2, 1, 0]⟩, ⟨-2, ![0, 3, 2, 1, 1]⟩, ⟨3, ![0, 3, 2, 2, 0]⟩, ⟨1, ![0, 3, 3, 0, 0]⟩, ⟨-1, ![0, 3, 3, 0, 1]⟩, ⟨2, ![0, 3, 3, 1, 0]⟩, ⟨-1, ![0, 3, 3, 1, 1]⟩, ⟨1, ![0, 3, 3, 2, 0]⟩, ⟨1, ![1, 0, 0, 0, 0]⟩, ⟨2, ![1, 0, 0, 0, 1]⟩, ⟨1, ![1, 0, 0, 0, 2]⟩, ⟨2, ![1, 0, 0, 1, 0]⟩, ⟨4, ![1, 0, 0, 1, 1]⟩, ⟨2, ![1, 0, 0, 1, 2]⟩, ⟨1, ![1, 0, 0, 2, 0]⟩, ⟨2, ![1, 0, 0, 2, 1]⟩, ⟨1, ![1, 0, 0, 2, 2]⟩, ⟨3, ![1, 0, 1, 0, 0]⟩, ⟨3, ![1, 0, 1, 0, 1]⟩, ⟨6, ![1, 0, 1, 1, 0]⟩, ⟨7, ![1, 0, 1, 1, 1]⟩, ⟨1, ![1, 0, 1, 1, 2]⟩, ⟨3, ![1, 0, 1, 2, 0]⟩, ⟨4, ![1, 0, 1, 2, 1]⟩, ⟨1, ![1, 0, 1, 2, 2]⟩, ⟨3, ![1, 0, 2, 0, 0]⟩, ⟨-1, ![1, 0, 2, 0, 2]⟩, ⟨6, ![1, 0, 2, 1, 0]⟩, ⟨2, ![1, 0, 2, 1, 1]⟩, ⟨-1, ![1, 0, 2, 1, 2]⟩, ⟨3, ![1, 0, 2, 2, 0]⟩, ⟨2, ![1, 0, 2, 2, 1]⟩, ⟨1, ![1, 0, 3, 0, 0]⟩, ⟨-1, ![1, 0, 3, 0, 1]⟩, ⟨2, ![1, 0, 3, 1, 0]⟩, ⟨-1, ![1, 0, 3, 1, 1]⟩, ⟨1, ![1, 0, 3, 2, 0]⟩, ⟨3, ![1, 1, 0, 0, 0]⟩, ⟨3, ![1, 1, 0, 0, 1]⟩, ⟨6, ![1, 1, 0, 1, 0]⟩, ⟨7, ![1, 1, 0, 1, 1]⟩, ⟨1, ![1, 1, 0, 1, 2]⟩, ⟨3, ![1, 1, 0, 2, 0]⟩, ⟨4, ![1, 1, 0, 2, 1]⟩, ⟨1, ![1, 1, 0, 2, 2]⟩, ⟨8, ![1, 1, 1, 0, 0]⟩, ⟨4, ![1, 1, 1, 0, 1]⟩, ⟨16, ![1, 1, 1, 1, 0]⟩, ⟨10, ![1, 1, 1, 1, 1]⟩, ⟨8, ![1, 1, 1, 2, 0]⟩, ⟨6, ![1, 1, 1, 2, 1]⟩, ⟨7, ![1, 1, 2, 0, 0]⟩, ⟨-1, ![1, 1, 2, 0, 1]⟩, ⟨14, ![1, 1, 2, 1, 0]⟩, ⟨1, ![1, 1, 2, 1, 1]⟩, ⟨-1, ![1, 1, 2, 1, 2]⟩, ⟨7, ![1, 1, 2, 2, 0]⟩, ⟨2, ![1, 1, 2, 2, 1]⟩, ⟨2, ![1, 1, 3, 0, 0]⟩, ⟨-2, ![1, 1, 3, 0, 1]⟩, ⟨4, ![1, 1, 3, 1, 0]⟩, ⟨-2, ![1, 1, 3, 1, 1]⟩, ⟨2, ![1, 1, 3, 2, 0]⟩, ⟨3, ![1, 2, 0, 0, 0]⟩, ⟨-1, ![1, 2, 0, 0, 2]⟩, ⟨6, ![1, 2, 0, 1, 0]⟩, ⟨2, ![1, 2, 0, 1, 1]⟩, ⟨-1, ![1, 2, 0, 1, 2]⟩, ⟨3, ![1, 2, 0, 2, 0]⟩, ⟨2, ![1, 2, 0, 2, 1]⟩, ⟨7, ![1, 2, 1, 0, 0]⟩, ⟨-1, ![1, 2, 1, 0, 1]⟩, ⟨14, ![1, 2, 1, 1, 0]⟩, ⟨1, ![1, 2, 1, 1, 1]⟩, ⟨-1, ![1, 2, 1, 1, 2]⟩, ⟨7, ![1, 2, 1, 2, 0]⟩, ⟨2, ![1, 2, 1, 2, 1]⟩, ⟨5, ![1, 2, 2, 0, 0]⟩, ⟨-2, ![1, 2, 2, 0, 1]⟩, ⟨1, ![1, 2, 2, 0, 2]⟩, ⟨10, ![1, 2, 2, 1, 0]⟩, ⟨-2, ![1, 2, 2, 1, 1]⟩, ⟨5, ![1, 2, 2, 2, 0]⟩, ⟨1, ![1, 2, 3, 0, 0]⟩, ⟨-1, ![1, 2, 3, 0, 1]⟩, ⟨2, ![1, 2, 3, 1, 0]⟩, ⟨-1, ![1, 2, 3, 1, 1]⟩, ⟨1, ![1, 2, 3, 2, 0]⟩, ⟨1, ![1, 3, 0, 0, 0]⟩, ⟨-1, ![1, 3, 0, 0, 1]⟩, ⟨2, ![1, 3, 0, 1, 0]⟩, ⟨-1, ![1, 3, 0, 1, 1]⟩, ⟨1, ![1, 3, 0, 2, 0]⟩, ⟨2, ![1, 3, 1, 0, 0]⟩, ⟨-2, ![1, 3, 1, 0, 1]⟩, ⟨4, ![1, 3, 1, 1, 0]⟩, ⟨-2, ![1, 3, 1, 1, 1]⟩, ⟨2, ![1, 3, 1, 2, 0]⟩, ⟨1, ![1, 3, 2, 0, 0]⟩, ⟨-1, ![1, 3, 2, 0, 1]⟩, ⟨2, ![1, 3, 2, 1, 0]⟩, ⟨-1, ![1, 3, 2, 1, 1]⟩, ⟨1, ![1, 3, 2, 2, 0]⟩, ⟨1, ![2, 0, 0, 0, 1]⟩, ⟨1, ![2, 0, 0, 0, 2]⟩, ⟨1, ![2, 0, 0, 1, 1]⟩, ⟨1, ![2, 0, 0, 1, 2]⟩, ⟨2, ![2, 0, 1, 0, 1]⟩, ⟨1, ![2, 0, 1, 0, 2]⟩, ⟨2, ![2, 0, 1, 1, 1]⟩, ⟨1, ![2, 0, 1, 1, 2]⟩, ⟨1, ![2, 0, 2, 0, 1]⟩, ⟨1, ![2, 0, 2, 1, 1]⟩, ⟨2, ![2, 1, 0, 0, 1]⟩, ⟨1, ![2, 1, 0, 0, 2]⟩, ⟨2, ![2, 1, 0, 1, 1]⟩, ⟨1, ![2, 1, 0, 1, 2]⟩, ⟨4, ![2, 1, 1, 0, 1]⟩, ⟨4, ![2, 1, 1, 1, 1]⟩, ⟨1, ![2, 1, 1, 1, 2]⟩, ⟨2, ![2, 1, 2, 0, 1]⟩, ⟨-1, ![2, 1, 2, 0, 2]⟩, ⟨2, ![2, 1, 2, 1, 1]⟩, ⟨1, ![2, 2, 0, 0, 1]⟩, ⟨1, ![2, 2, 0, 1, 1]⟩, ⟨2, ![2, 2, 1, 0, 1]⟩, ⟨-1, ![2, 2, 1, 0, 2]⟩, ⟨2, ![2, 2, 1, 1, 1]⟩, ⟨1, ![2, 2, 2, 0, 1]⟩, ⟨-1, ![2, 2, 2, 0, 2]⟩, ⟨1, ![2, 2, 2, 1, 1]⟩]

private def rem1 : List (Term 5) := [⟨1, ![0, 0, 0, 1, 0]⟩, ⟨1, ![0, 0, 0, 1, 1]⟩, ⟨1, ![0, 0, 0, 2, 0]⟩, ⟨2, ![0, 0, 0, 2, 1]⟩, ⟨1, ![0, 0, 0, 2, 2]⟩, ⟨3, ![0, 0, 1, 1, 0]⟩, ⟨3, ![0, 0, 1, 1, 1]⟩, ⟨1, ![0, 0, 1, 1, 2]⟩, ⟨3, ![0, 0, 1, 2, 0]⟩, ⟨4, ![0, 0, 1, 2, 1]⟩, ⟨1, ![0, 0, 1, 2, 2]⟩, ⟨3, ![0, 0, 2, 1, 0]⟩, ⟨2, ![0, 0, 2, 1, 1]⟩, ⟨3, ![0, 0, 2, 2, 0]⟩, ⟨2, ![0, 0, 2, 2, 1]⟩, ⟨1, ![0, 0, 3, 1, 0]⟩, ⟨1, ![0, 0, 3, 2, 0]⟩, ⟨3, ![0, 1, 0, 1, 0]⟩, ⟨3, ![0, 1, 0, 1, 1]⟩, ⟨1, ![0, 1, 0, 1, 2]⟩, ⟨3, ![0, 1, 0, 2, 0]⟩, ⟨4, ![0, 1, 0, 2, 1]⟩, ⟨1, ![0, 1, 0, 2, 2]⟩, ⟨10, ![0, 1, 1, 1, 0]⟩, ⟨6, ![0, 1, 1, 1, 1]⟩, ⟨9, ![0, 1, 1, 2, 0]⟩, ⟨8, ![0, 1, 1, 2, 1]⟩, ⟨1, ![0, 1, 1, 2, 2]⟩, ⟨10, ![0, 1, 2, 1, 0]⟩, ⟨3, ![0, 1, 2, 1, 1]⟩, ⟨9, ![0, 1, 2, 2, 0]⟩, ⟨4, ![0, 1, 2, 2, 1]⟩, ⟨3, ![0, 1, 3, 1, 0]⟩, ⟨3, ![0, 1, 3, 2, 0]⟩, ⟨3, ![0, 2, 0, 1, 0]⟩, ⟨2, ![0, 2, 0, 1, 1]⟩, ⟨3, ![0, 2, 0, 2, 0]⟩, ⟨2, ![0, 2, 0, 2, 1]⟩, ⟨10, ![0, 2, 1, 1, 0]⟩, ⟨3, ![0, 2, 1, 1, 1]⟩, ⟨9, ![0, 2, 1, 2, 0]⟩, ⟨4, ![0, 2, 1, 2, 1]⟩, ⟨10, ![0, 2, 2, 1, 0]⟩, ⟨1, ![0, 2, 2, 1, 1]⟩, ⟨9, ![0, 2, 2, 2, 0]⟩, ⟨2, ![0, 2, 2, 2, 1]⟩, ⟨3, ![0, 2, 3, 1, 0]⟩, ⟨3, ![0, 2, 3, 2, 0]⟩, ⟨1, ![0, 3, 0, 1, 0]⟩, ⟨1, ![0, 3, 0, 2, 0]⟩, ⟨3, ![0, 3, 1, 1, 0]⟩, ⟨3, ![0, 3, 1, 2, 0]⟩, ⟨3, ![0, 3, 2, 1, 0]⟩, ⟨3, ![0, 3, 2, 2, 0]⟩, ⟨1, ![0, 3, 3, 1, 0]⟩, ⟨1, ![0, 3, 3, 2, 0]⟩, ⟨1, ![1, 0, 0, 1, 0]⟩, ⟨1, ![1, 0, 0, 1, 1]⟩, ⟨1, ![1, 0, 0, 2, 0]⟩, ⟨2, ![1, 0, 0, 2, 1]⟩, ⟨1, ![1, 0, 0, 2, 2]⟩, ⟨3, ![1, 0, 1, 1, 0]⟩, ⟨2, ![1, 0, 1, 1, 1]⟩, ⟨3, ![1, 0, 1, 2, 0]⟩, ⟨4, ![1, 0, 1, 2, 1]⟩, ⟨1, ![1, 0, 1, 2, 2]⟩, ⟨2, ![1, 0, 2, 1, 0]⟩, ⟨3, ![1, 0, 2, 2, 0]⟩, ⟨2, ![1, 0, 2, 2, 1]⟩, ⟨1, ![1, 0, 3, 2, 0]⟩, ⟨3, ![1, 1, 0, 1, 0]⟩, ⟨2, ![1, 1, 0, 1, 1]⟩, ⟨3, ![1, 1, 0, 2, 0]⟩, ⟨4, ![1, 1, 0, 2, 1]⟩, ⟨1, ![1, 1, 0, 2, 2]⟩, ⟨9, ![1, 1, 1, 1, 0]⟩, ⟨3, ![1, 1, 1, 1, 1]⟩, ⟨8, ![1, 1, 1, 2, 0]⟩, ⟨6, ![1, 1, 1, 2, 1]⟩, ⟨7, ![1, 1, 2, 1, 0]⟩, ⟨7, ![1, 1, 2, 2, 0]⟩, ⟨2, ![1, 1, 2, 2, 1]⟩, ⟨1, ![1, 1, 3, 1, 0]⟩, ⟨2, ![1, 1, 3, 2, 0]⟩, ⟨2, ![1, 2, 0, 1, 0]⟩, ⟨3, ![1, 2, 0, 2, 0]⟩, ⟨2, ![1, 2, 0, 2, 1]⟩, ⟨7, ![1, 2, 1, 1, 0]⟩, ⟨7, ![1, 2, 1, 2, 0]⟩, ⟨2, ![1, 2, 1, 2, 1]⟩, ⟨6, ![1, 2, 2, 1, 0]⟩, ⟨5, ![1, 2, 2, 2, 0]⟩, ⟨1, ![1, 2, 3, 1, 0]⟩, ⟨1, ![1, 2, 3, 2, 0]⟩, ⟨1, ![1, 3, 0, 2, 0]⟩, ⟨1, ![1, 3, 1, 1, 0]⟩, ⟨2, ![1, 3, 1, 2, 0]⟩, ⟨1, ![1, 3, 2, 1, 0]⟩, ⟨1, ![1, 3, 2, 2, 0]⟩, ⟨1, ![2, 1, 1, 1, 1]⟩, ⟨1, ![2, 1, 2, 1, 1]⟩, ⟨1, ![2, 1, 2, 1, 2]⟩, ⟨1, ![2, 2, 1, 1, 1]⟩, ⟨1, ![2, 2, 1, 1, 2]⟩, ⟨1, ![2, 2, 2, 1, 1]⟩]
private def pieces1 : List (Term 5 × Fin 5) := [  (⟨1, ![0, 1, 1, 1, 1]⟩, 1),
  (⟨1, ![0, 1, 1, 1, 1]⟩, 2),
  (⟨1, ![0, 0, 0, 1, 1]⟩, 3),
  (⟨1, ![0, 1, 1, 1, 1]⟩, 3),
  (⟨1, ![0, 1, 2, 1, 0]⟩, 3),
  (⟨1, ![0, 2, 1, 1, 0]⟩, 3),
  (⟨1, ![0, 2, 2, 1, 0]⟩, 3),
  (⟨1, ![1, 0, 0, 1, 1]⟩, 3),
  (⟨1, ![1, 0, 1, 1, 1]⟩, 3),
  (⟨1, ![1, 0, 2, 1, 0]⟩, 3),
  (⟨1, ![1, 1, 0, 1, 1]⟩, 3),
  (⟨1, ![1, 1, 2, 1, 0]⟩, 3),
  (⟨1, ![1, 2, 0, 1, 0]⟩, 3),
  (⟨1, ![1, 2, 1, 1, 0]⟩, 3),
  (⟨1, ![0, 0, 0, 1, 0]⟩, 4),
  (⟨1, ![0, 0, 1, 0, 0]⟩, 4),
  (⟨1, ![0, 0, 1, 1, 0]⟩, 4),
  (⟨1, ![0, 1, 0, 0, 0]⟩, 4),
  (⟨1, ![0, 1, 0, 1, 0]⟩, 4),
  (⟨1, ![0, 1, 1, 0, 0]⟩, 4)]

private theorem factorPos1 : PositiveOnBudget axes fac1 :=
  SectionCombination.positive_of_check axes 3 1 1 fac1 gen 4
    rem1 pieces1 (by decide +kernel) (sign _) (fun p _ => sign p.2)

theorem evaluate_pos : PositiveOnBudget axes (FiveSectionData.terms 30) := by
  apply SectionFactorBudget.positive_product _ _ [fac0, fac1] (by decide +kernel)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact factorPos0
  · exact factorPos1

end Row7

end OMA.MDO4.FiveSubfaceSecond
