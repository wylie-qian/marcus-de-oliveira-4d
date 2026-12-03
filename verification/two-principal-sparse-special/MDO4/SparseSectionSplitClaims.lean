import MDO4.SparseSpecialSections
import MDO4.SparseSpecialSingleton
import MDO4.SparseSectionSplit17
import MDO4.SparseSectionSplit21
import MDO4.SparseSectionSplit22

/-! The signed numerator and strict unitary cost give the exact factor claims. -/
namespace OMA.MDO4.SparseSectionSplitClaims

open scoped BigOperators Matrix
open BlockGapRelabel (Mat)
open BlockGapCoordinates (expectation exceptional ordinaryCost)
open SpectralOrbit (Unitary4 Perm)
open SectionPolynomial (value)
open SixSectionData (axes terms)
open CanonicalContactNormalization (axis ray mean_ray)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem factor21 (y : Fin 6 → ℝ) : value y (terms 21) = (1+y 5)*value y SixTwoSingletonData.stripped := by
  let p := SectionExpression.Expr.mul (.add (FiveChamberCertificate.constant 1)
    (FiveChamberCertificate.coordinate 5)) (.table SixTwoSingletonData.stripped)
  change (SectionExpression.Expr.table (terms 21)).value y = _
  rw [SectionExpression.value_eq_of_check 3 _ p (by decide +kernel) y]
  simp only [p, SectionExpression.Expr.value, FiveChamberCertificate.constant_value,
    FiveChamberCertificate.coordinate_value, Int.cast_one]

theorem spectral17 (A : Mat) (M μ : ℝ) (y : Fin 6 → ℝ) (hA : A.rank ≤ 2) (hμ : 0 < μ)
    (hy : ∀ a, 0 ≤ y a) (hg : ∀ s : Perm, M-(∏ r, A r (s r)).re =
      μ*(ray s+∑ i, y i * axis (axes 17 i) s)) : SparseSectionSplit17.packedValue y = 0 := by
  rw [SparseSectionSplit17.value_eq]
  have hz := SparseSectionSplitCommon.spectral (axes 17) _ SparseSpecialSections.identity17 A M μ y hA hμ hy hg
  exact hz

theorem sign17 (V : Unitary4) (y : Fin 6 → ℝ) (hy : ∀ i, 0 < y i)
    (hcost : (∑ i, y i*ordinaryCost (weight V) (axes 17 i)) < -(∑ s, ray s * weight V s)) :
    0 < SparseSectionSplit17.packedValue y := by
  have hcost' : (∑ i, y i*ordinaryCost (weight V) (axes 17 i)) < -expectation (weight V) exceptional :=
    (mean_ray V).symm ▸ hcost
  rw [SparseSectionSplit17.value_eq]
  simpa only [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial] using
    (SparseSpecialProjected.row17_pos V y (fun i => (hy i).le) hcost')

theorem spectral21 (A : Mat) (M μ : ℝ) (y : Fin 6 → ℝ) (hA : A.rank ≤ 2) (hμ : 0 < μ)
    (hy : ∀ a, 0 ≤ y a) (hg : ∀ s : Perm, M-(∏ r, A r (s r)).re =
      μ*(ray s+∑ i, y i * axis (axes 21 i) s)) : SparseSectionSplit21.packedValue y = 0 := by
  rw [SparseSectionSplit21.value_eq]
  have hz := SparseSectionSplitCommon.spectral (axes 21) _ SparseSpecialSections.identity21 A M μ y hA hμ hy hg
  change value y (terms 21) = 0 at hz
  rw [factor21] at hz
  have hp : 0 < 1+y 5 := add_pos_of_pos_of_nonneg zero_lt_one (hy 5)
  exact (mul_eq_zero.mp hz).resolve_left hp.ne'

theorem sign21 (V : Unitary4) (y : Fin 6 → ℝ) (hy : ∀ i, 0 < y i)
    (hcost : (∑ i, y i*ordinaryCost (weight V) (axes 21 i)) < -(∑ s, ray s * weight V s)) :
    0 < SparseSectionSplit21.packedValue y := by
  have hcost' : (∑ i, y i*ordinaryCost (weight V) (axes 21 i)) < -expectation (weight V) exceptional :=
    (mean_ray V).symm ▸ hcost
  rw [SparseSectionSplit21.value_eq]
  exact SparseSpecialSingleton.divisor_pos V y hy hcost'

theorem spectral22 (A : Mat) (M μ : ℝ) (y : Fin 6 → ℝ) (hA : A.rank ≤ 2) (hμ : 0 < μ)
    (hy : ∀ a, 0 ≤ y a) (hg : ∀ s : Perm, M-(∏ r, A r (s r)).re =
      μ*(ray s+∑ i, y i * axis (axes 22 i) s)) : SparseSectionSplit22.packedValue y = 0 := by
  rw [SparseSectionSplit22.value_eq]
  have hz := SparseSectionSplitCommon.spectral (axes 22) _ SparseSpecialSections.identity22 A M μ y hA hμ hy hg
  exact hz

theorem sign22 (V : Unitary4) (y : Fin 6 → ℝ) (hy : ∀ i, 0 < y i)
    (hcost : (∑ i, y i*ordinaryCost (weight V) (axes 22 i)) < -(∑ s, ray s * weight V s)) :
    0 < SparseSectionSplit22.packedValue y := by
  have hcost' : (∑ i, y i*ordinaryCost (weight V) (axes 22 i)) < -expectation (weight V) exceptional :=
    (mean_ray V).symm ▸ hcost
  rw [SparseSectionSplit22.value_eq]
  simpa only [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial] using
    (CompactMixedCap.evaluate_pos_of_face FiveSectionProjection.evaluate_pos_two_principals_ccf
    V y (fun i => (hy i).le) hcost')

end OMA.MDO4.SparseSectionSplitClaims
