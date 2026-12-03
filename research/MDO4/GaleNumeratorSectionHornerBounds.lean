import MDO4.GaleNumeratorSectionFast
import MDO4.GaleSectionTreeHorner

/-! Verify degree and coefficient mass directly on the matching section tree. -/
namespace OMA.MDO4.GaleNumeratorSection

open SectionTree (Level)
open GaleSectionTreeHorner (measure measure_degree_le measure_mass)
open scoped BigOperators

variable {s : ℕ}

private theorem fits_degree_iff (terms : List (SectionPolynomial.Term s)) :
    fitsDegree terms = true ↔ ∀ t ∈ terms, ∑ i, t.powers i ≤ 9 := by
  simp only [fitsDegree, List.all_eq_true, decide_eq_true_eq]
  change (∀ t ∈ terms, ((List.finRange s).map t.powers).sum ≤ 9) ↔ _
  simp only [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]

/-- Bound the degree and radix mass with a single traversal of the tree. -/
def hornerBounds (axes : Fin s → Fin 13) (levels : Array Level) (root bits : ℕ) : Bool :=
  let m := measure s levels root
  decide (m.2 ≤ 10) &&
    decide (fastMass axes+((-12:ℤ)*12^10).natAbs*((selectedCode axes).mass*m.1) < 2^bits)

theorem hornerBounds_eq (axes : Fin s → Fin 13) (levels : Array Level) (root bits : ℕ) :
    hornerBounds axes levels root bits =
      (fitsDegree (SectionTree.terms s levels root) &&
        decide (fastMass axes+comparisonMass axes (SectionTree.terms s levels root) < 2^bits)) := by
  have hdeg : decide ((measure s levels root).2 ≤ 10) = fitsDegree (SectionTree.terms s levels root) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, fits_degree_iff]
    exact measure_degree_le s levels root 9
  simp only [hornerBounds, hdeg, measure_mass, comparisonMass]
  rfl

end OMA.MDO4.GaleNumeratorSection
