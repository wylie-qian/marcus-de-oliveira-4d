import MDO4.GaleNumeratorSection
import MDO4.GaleCanonicalBudget
import MDO4.SectionFactorBudget

/-! Convert section identities for the signed height numerator into the original unitary budget. -/
namespace OMA.MDO4.GaleNumeratorBudget

open scoped BigOperators
open BlockGapCoordinates (exceptional ordinary ordinaryCost expectation)
open BlockGapRelabel (Mat rankTwoGap)
open BudgetSymmetry (BudgetOn)
open GaleCanonicalBudget (normalizedScores)
open GaleHeightNumerator (numerator)
open GaleMatchingCoordinates (extend)
open GaleNumeratorSection (sectionGap)
open SectionPolynomial (Term value)
open SevenContactTarget (positiveSupport)
open SpectralCubic (coordinates)
open SpectralMatching (basisIndex)
open SpectralOrbit (Unitary4)

variable {s : ℕ}

/-- On the section, the degree-ten numerator is the signed matching polynomial
times the selected linear matching and a fixed nonzero normalization. -/
def SectionIdentity (axes : Fin s → Fin 13) (q : (Fin s → ℝ) → ℝ) : Prop :=
  ∀ y, numerator (sectionGap axes y) = (-12:ℝ)*12^10*extend (sectionGap axes y) 2*q y

private theorem restrict_sum (axes : Fin s ↪ Fin 13) (x : Fin 13 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : positiveSupport x ⊆ Finset.univ.map axes) (f : Fin 13 → ℝ) :
    (∑ i, x i*f i) = ∑ a, x (axes a)*f (axes a) := by
  classical
  calc
    _ = ∑ i ∈ Finset.univ.map axes, x i*f i := by
      apply Eq.symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have hn : ¬ 0 < x i := fun h => hi (hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
      rw [le_antisymm (le_of_not_gt hn) (hx i), zero_mul]
    _ = _ := Finset.sum_map _ _ _

private theorem restrict_gap (axes : Fin s ↪ Fin 13) (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hs : positiveSupport x ⊆ Finset.univ.map axes) :
    sectionGap axes (x ∘ axes) = normalizedScores x := by
  funext j
  rw [GaleNumeratorSection.sectionGap_apply, normalizedScores,
    restrict_sum axes x hx hs (fun a => ordinary a (basisIndex j))]
  rfl

/-- Every realized gap in the section is a zero of its signed polynomial,
including the zero quadratic-height locus and every supported boundary. -/
theorem zero_of_realized (axes : Fin s ↪ Fin 13) {q : (Fin s → ℝ) → ℝ}
    (hid : SectionIdentity axes q) (A : Mat) (hA : A.rank ≤ 2) (M μ : ℝ) (hμ : 0 < μ)
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i) (hs : positiveSupport x ⊆ Finset.univ.map axes)
    (hg : ∀ p, rankTwoGap A M p = μ*(exceptional p+∑ i, x i*ordinary i p)) :
    q (x ∘ axes) = 0 := by
  have he := restrict_gap axes x hx hs
  obtain ⟨B,hB,hscore⟩ := GaleIndexedGap.exists_normalized A hA M μ hμ.ne' (normalizedScores x)
    (fun j => hg (basisIndex j))
  have hz := GaleHeightNumerator.numerator_zero_of_rank_two B hB _ _ hscore
  rw [← he, hid] at hz
  have hsign : extend (sectionGap axes (x ∘ axes)) 2 < 0 := by
    rw [he]
    exact GaleCanonicalMatching.canonical_neg x hx
  exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by norm_num) hsign.ne)

/-- Transfer nonvanishing under the genuine unitary cost to each specified support.
The strict coordinates are exactly those in the support. -/
theorem budgetOn_of_nonzero (axes : Fin s ↪ Fin 13) {S : Finset (Fin 13)}
    (hs : S ⊆ Finset.univ.map axes) {q : (Fin s → ℝ) → ℝ} (hid : SectionIdentity axes q)
    (hn : ∀ (U : Unitary4) (y : Fin s → ℝ), (∀ a, 0 ≤ y a) → (∀ a, axes a ∈ S → 0 < y a) →
      (∑ a, y a*ordinaryCost (weight U) (axes a)) < -expectation (weight U) exceptional →
      q y ≠ 0) : BudgetOn S := by
  intro U A M μ x hA hμ hx hg hsupport _
  apply le_of_not_gt
  intro hc
  have hsub := hsupport.symm ▸ hs
  rw [restrict_sum axes x hx hsub] at hc
  have hy (a : Fin s) (ha : axes a ∈ S) : 0 < x (axes a) :=
    (Finset.mem_filter.mp (hsupport.symm ▸ ha : axes a ∈ positiveSupport x)).2
  exact hn U (x ∘ axes) (fun a => hx (axes a)) hy hc (zero_of_realized axes hid A hA M μ hμ x hx hsub hg)

/-- A closed sign certificate in the existing sparse-table format handles every face of these axes. -/
theorem budgetOn_of_positive_terms (axes : Fin s ↪ Fin 13) {S : Finset (Fin 13)}
    (hs : S ⊆ Finset.univ.map axes) (terms : List (Term s))
    (hid : SectionIdentity axes (fun y => value y terms))
    (hp : SectionFactorBudget.PositiveOnBudget axes terms) : BudgetOn S := by
  apply budgetOn_of_nonzero axes hs hid
  intro U y hy _ hc
  simpa only [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial] using (hp U y hy hc).ne'

/-- A spectral exclusion may use the same normalized matrix on all 24 permutations,
the signed root equation and the strict cost of the original unitary. -/
theorem budgetOn_of_excluded (axes : Fin s ↪ Fin 13) {S : Finset (Fin 13)}
    (hs : S ⊆ Finset.univ.map axes) {q : (Fin s → ℝ) → ℝ} (hid : SectionIdentity axes q)
    (hn : ∀ (U : Unitary4) (B : Mat) (m : ℝ) (y : Fin s → ℝ), B.rank ≤ 2 →
      (∀ a, 0 ≤ y a) → (∀ a, axes a ∈ S → 0 < y a) →
      (∑ a, y a*ordinaryCost (weight U) (axes a)) < -expectation (weight U) exceptional →
      (∀ p, (SpectralCubic.products B p).re = m-(exceptional p+∑ a, y a*ordinary (axes a) p)) →
      q y = 0 → False) : BudgetOn S := by
  intro U A M μ x hA hμ hx hg hsupport _
  apply le_of_not_gt
  intro hc
  have hsub := hsupport.symm ▸ hs
  rw [restrict_sum axes x hx hsub] at hc
  let B : Mat := Matrix.diagonal (fun i : Fin 4 => if i = 0 then ((μ⁻¹ : ℝ) : ℂ) else 1) * A
  refine hn U B (M/μ) (x ∘ axes) ((Matrix.rank_mul_le_right _ _).trans hA) (fun a => hx _) ?_
    hc ?_ (zero_of_realized axes hid A hA M μ hμ x hx hsub hg)
  · intro a ha
    exact (Finset.mem_filter.mp (hsupport.symm ▸ ha : axes a ∈ positiveSupport x)).2
  · intro p
    have hp := hg p
    change M-(SpectralCubic.products A p).re = _ at hp
    rw [restrict_sum axes x hx hsub] at hp
    have he : SpectralCubic.products B p = ((μ⁻¹ : ℝ) : ℂ)*SpectralCubic.products A p := by
      simp [B,SpectralCubic.products,Matrix.diagonal_mul,Fin.prod_univ_four,mul_assoc]
    rw [he]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Function.comp_apply]
    field_simp [hμ.ne']
    linarith only [hp]

end OMA.MDO4.GaleNumeratorBudget
