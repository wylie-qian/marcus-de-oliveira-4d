import MDO4.KroneckerBases
import MDO4.SharpSectionBound
import MDO4.SixKroneckerKernel
import MDO4.TripleSectionCertificate

/-! Recover a six-axis square from three verified integer evaluations. -/

namespace OMA.MDO4.SixKroneckerSquare

open scoped BigOperators
open MvPolynomial
open SectionPolynomial (Term mass polynomial)
open SixSectionData (axes terms)
open SixKroneckerKernel (base Checked base_injective base_ne_zero base_product eliminant_eq_of_checked)
open SpectralEliminant (eliminant)
open SpectralCoefficientBound (sectionGap)

section TableBounds

set_option maxRecDepth 60000
set_option maxHeartbeats 100000000
set_option Elab.async false

private def TableChecked (j : Fin 103) : Prop :=
  mass (terms j) ≤ 2^16 ∧ ∀ t ∈ terms j, ∀ i, t.powers i ≤ 3

private instance (j : Fin 103) : Decidable (TableChecked j) := by
  unfold TableChecked
  infer_instance

private theorem table_checked (j : Fin 103) : TableChecked j := by
  fin_cases j <;> decide +kernel

end TableBounds

/-- Each of the 103 signed tables has coefficient mass at most `2^16`. -/
theorem terms_mass_le (j : Fin 103) : mass (terms j) ≤ 2^16 :=
  (table_checked j).1

/-- Each variable in every six-axis factor has degree at most three. -/
theorem terms_powers_le (j : Fin 103) (i : Fin 6) (t : Term 6) (h : t ∈ terms j) :
    t.powers i ≤ 3 :=
  (table_checked j).2 t h i

private def baseEmbedding : Fin 3 ↪ ℤ := ⟨base, base_injective⟩
private def bases : Finset ℤ := Finset.univ.map baseEmbedding

private theorem zero_not_mem_bases : 0 ∉ bases := by
  intro h
  obtain ⟨i, _, he⟩ := Finset.mem_map.mp h
  exact base_ne_zero i he

private theorem product_abs_bases : (∏ b ∈ bases, |b|) = (2 : ℤ)^97 := by
  rw [bases, Finset.prod_map]
  change (∏ i : Fin 3, |base i|) = _
  have hp (i : Fin 3) : 0 ≤ base i := by unfold base; positivity
  simpa only [abs_of_nonneg (hp _)] using base_product

/-- Three checked values determine the eliminant square over the entire six-axis section. -/
theorem square_of_checked (j : Fin 103) (h : ∀ i, Checked j i) :
    eliminant (sectionGap (axes j)) =
      -(432 : MvPolynomial (Fin 6) ℤ)*(polynomial (terms j))^2 := by
  apply KroneckerBases.square_of_evaluations (axes j) (terms j) (terms_powers_le j) bases zero_not_mem_bases
  · rw [product_abs_bases]
    exact SharpSectionBound.difference_bound _ _ (PolynomialBounds.mono
      (SectionPolynomial.majorized_polynomial _) (terms_mass_le j))
  · intro b hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hb
    dsimp only
    rw [TripleSectionCertificate.eval_section_gap]
    exact eliminant_eq_of_checked j i (h i)

end OMA.MDO4.SixKroneckerSquare
