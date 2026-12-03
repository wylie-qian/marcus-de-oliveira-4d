import MDO4.GaleNumeratorSectionSix

/-! An exact identity from two projections that successively separate the homogeneous monomials. -/
namespace OMA.MDO4.GaleNumeratorSection.Six

open GaleHeightNumerator (numerator)
open GaleMatchingCoordinates (extend)
open GalePackedHomogeneous (SeparatesSubsets eval_eq_of_shifted_subset_checks)
open SixSectionData (axes terms)

theorem identity_of_subset_checks {m : ℕ} (w : Fin m → Fin 7 → ℕ)
    (hw : SeparatesSubsets w 10) (hz : ∀ r, w r (Fin.last 6) = 0)
    (j : Fin 103) (hb : boundsCheck j = true)
    (hp : ∀ r, fastCheck (axes j) (terms j) (w r) bits = true) (x : Fin 6 → ℝ) :
    numerator (sectionGap (axes j) x) =
      (-12:ℝ)*12^10*extend (sectionGap (axes j) x) 2*SectionPolynomial.value x (terms j) := by
  simp only [boundsCheck, Bool.and_eq_true, decide_eq_true_eq, fastMass_eq, comparisonMass_eq] at hb
  have he := eval_eq_of_shifted_subset_checks hw bits (sectionNumerator (axes j))
    (comparison (axes j) (terms j))
    (fun r => checkShifted_of_fastCheck _ _ _ _ (hz r) hb.1 hb.2 (hp r)) (Fin.snoc x 1)
  rwa [eval_sectionNumerator_at, eval_comparison _ _ hb.1] at he

end OMA.MDO4.GaleNumeratorSection.Six
