import MDO4.PrincipalPairClosed
import MDO4.GaleNumeratorBudget
import MDO4.GaleNumeratorSectionSixBounds
import MDO4.GaleNumeratorSectionSixPeeling
import MDO4.GaleNumeratorSectionSixPeelingComparisons
import MDO4.GalePeelingCheck
import MDO4.CompactChamberDFF41Low
import MDO4.FivePrincipalBernstein
import MDO4.SixDoubleCapHigh

/-! The genuine unitary budget on three regions of the closed support of section 41. -/
namespace OMA.MDO4.Section41Cases

open scoped BigOperators Matrix
open SpectralOrbit (Unitary4)
open BlockGapRelabel (Mat)
open BlockGapCoordinates (ordinaryCost expectation exceptional)
open CanonicalContactNormalization (ray mean_ray)
open PrincipalPairClosed (RawGap rawGap_iff)
open SevenContactTarget (positiveSupport)
open SectionPolynomial (Term value)
open SectionEmbedding (liftTable)
open DoubleDCFHighParameters (retained)
open SixSectionData (axes terms)
open GaleNumeratorSection.Six (boundsCheck bits identity_of_subset_checks)

private def support : Finset (Fin 13) := {0,1,3,9,10,11}

private abbrev Within (U : Unitary4) (x : Fin 6 → ℝ) : Prop :=
  (∑ i, x i * ordinaryCost (weight U) (axes 41 i)) < -expectation (weight U) exceptional

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem bounds : boundsCheck 41 = true := by
  exact GaleNumeratorSection.Six.allBounds 41

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem comparisons (r : Fin 2) :
    GaleNumeratorSection.fastCheck (axes 41) (terms 41) (GalePeelingCheck.weights r) bits = true := by
  exact GaleNumeratorSection.Six.Peeling.comparison_checked 41 r

private theorem identityOn :
    GaleNumeratorBudget.SectionIdentity (axes 41) (fun x => value x (terms 41)) := by
  intro x
  apply identity_of_subset_checks GalePeelingCheck.weights GalePeelingCheck.separatesSubsets _ 41 bounds _ x
  · intro r
    fin_cases r <;> decide +kernel
  · exact comparisons

private theorem restrict_sum {s : ℕ} (a : Fin s ↪ Fin 13) (x : Fin 13 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : positiveSupport x ⊆ Finset.univ.map a) (f : Fin 13 → ℝ) :
    (∑ i, x i*f i) = ∑ i, x (a i)*f (a i) := by
  classical
  calc
    _ = ∑ i ∈ Finset.univ.map a, x i*f i := by
      apply Eq.symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have hn : ¬ 0 < x i := fun h => hi (hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
      rw [le_antisymm (le_of_not_gt hn) (hx i), zero_mul]
    _ = _ := Finset.sum_map _ _ _

private theorem result (V : Unitary4) (A : Mat) (M μ : ℝ) (x : Fin 13 → ℝ)
    (hA : A.rank ≤ 2) (hμ : 0 < μ) (hx : ∀ i, 0 ≤ x i) (hg : RawGap A M μ x)
    (hs : positiveSupport x ⊆ support)
    (hp : Within V (x ∘ axes 41) →
      0 < SectionBudget.evaluate (x ∘ axes 41) (SectionPolynomial.polynomial (terms 41))) :
    -(∑ s, ray s * weight V s) ≤ ∑ i, x i * ordinaryCost (weight V) i := by
  rw [← mean_ray]
  apply le_of_not_gt
  intro hf
  have he : Finset.univ.map (axes 41) = support := by decide +kernel
  have hsub : positiveSupport x ⊆ Finset.univ.map (axes 41) := he.symm ▸ hs
  rw [restrict_sum (axes 41) x hx hsub] at hf
  have hpos := hp hf
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial] at hpos
  exact hpos.ne' (GaleNumeratorBudget.zero_of_realized (axes 41) identityOn A hA M μ hμ x hx hsub
    ((rawGap_iff ..).mp hg))

private theorem value_filter_of_zero (x : Fin 6 → ℝ) (hx : x 5 = 0) (p : List (Term 6)) :
    value x p = value x (p.filter (fun t => t.powers 5 == 0)) := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    by_cases hz : t.powers 5 = 0
    · simp only [List.filter_cons, beq_iff_eq, hz, if_true, value, ih]
    · have hp : (∏ i, x i ^ t.powers i) = 0 := Finset.prod_eq_zero (Finset.mem_univ 5) (by
        rw [hx, zero_pow hz])
      simp only [List.filter_cons, beq_iff_eq, hz, if_false, value, hp, mul_zero, zero_add, ih]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 220000000 in
private theorem zero_pos {U : Unitary4} (x : Fin 6 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hc : Within U x) (hzero : x 5 = 0) :
    0 < SectionBudget.evaluate x (SectionPolynomial.polynomial (terms 41)) := by
  have hd := SectionEmbedding.restrict_budget U 0 (FiveSectionData.axes 18) (axes 41) retained
    (by decide +kernel) x hx hc
  have hpos := FivePrincipalBernstein.evaluate_pos (BudgetSymmetry.stabilizerUnitary 0 U)
    (x ∘ retained) (fun _ => hx _) hd
  have he := SectionExpression.value_eq_of_check 3 (.table ((terms 41).filter (fun t => t.powers 5 == 0)))
    (.table (liftTable retained (FiveSectionData.terms 18))) (by decide +kernel) x
  simp only [SectionExpression.Expr.value] at he
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial] at hpos ⊢
  rw [value_filter_of_zero x hzero, he, SectionEmbedding.value_lift retained retained.injective]
  exact hpos

/-- If the spectator vanishes, the section is the five-axis row 18. -/
theorem zero_case (V : Unitary4) (A : Mat) (M μ : ℝ) (x : Fin 13 → ℝ)
    (hA : A.rank ≤ 2) (hμ : 0 < μ) (hx : ∀ i, 0 ≤ x i) (hg : RawGap A M μ x)
    (_hn : (∑ s, ray s * weight V s) < 0) (hs : positiveSupport x ⊆ support) (hzero : x 11 = 0) :
    -(∑ s, ray s * weight V s) ≤ ∑ i, x i * ordinaryCost (weight V) i := by
  apply result V A M μ x hA hμ hx hg hs
  intro hc
  exact zero_pos (x ∘ axes 41) (fun i => hx _) hc hzero

/-- The two nonconstant slopes are nonnegative below the closed cap. -/
theorem low_case (V : Unitary4) (A : Mat) (M μ : ℝ) (x : Fin 13 → ℝ)
    (hA : A.rank ≤ 2) (hμ : 0 < μ) (hx : ∀ i, 0 ≤ x i) (hg : RawGap A M μ x)
    (_hn : (∑ s, ray s * weight V s) < 0) (hs : positiveSupport x ⊆ support)
    (_hpos : 0 < x 11) (hcap : x 1*x 3 ≤ 1-x 0*x 1) :
    -(∑ s, ray s * weight V s) ≤ ∑ i, x i * ordinaryCost (weight V) i := by
  apply result V A M μ x hA hμ hx hg hs
  intro hc
  exact CompactChamberDFF41Low.evaluate_pos_of_cap_and_lower FivePrincipalBernstein.evaluate_pos
    V (x ∘ axes 41) (fun i => hx _) hc hcap

/-- The high-region chart applies with a positive spectator. -/
theorem high_case (V : Unitary4) (A : Mat) (M μ : ℝ) (x : Fin 13 → ℝ)
    (hA : A.rank ≤ 2) (hμ : 0 < μ) (hx : ∀ i, 0 ≤ x i) (hg : RawGap A M μ x)
    (_hn : (∑ s, ray s * weight V s) < 0) (hs : positiveSupport x ⊆ support)
    (hpos : 0 < x 11) (hcap : 1-x 0*x 1 < x 1*x 3) :
    -(∑ s, ray s * weight V s) ≤ ∑ i, x i * ordinaryCost (weight V) i := by
  apply result V A M μ x hA hμ hx hg hs
  intro hc
  exact SixDoubleCapHigh.evaluate_pos_of_high V (x ∘ axes 41) (fun i => hx _) hc hpos hcap

end OMA.MDO4.Section41Cases
