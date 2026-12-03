import MDO4.SparseSpecialFour
import MDO4.ThreePrincipalPairFullSupport
import MDO4.GaleNumeratorSectionSixBounds
import MDO4.GaleNumeratorSectionSixPeeling
import MDO4.GaleNumeratorSectionSixPeelingComparisons
import MDO4.GalePeelingCheck
import MDO4.FiveSectionProjection
import Mathlib.Combinatorics.Colex
import MDO4.SparseSpecialProjected
import MDO4.SparseSpecialSingleton
import MDO4.CompactMixedCap
import MDO4.SparseSpecialCompression
/-! Signed section identities and the certified budgets on the four exact supports. -/

namespace OMA.MDO4.SparseSpecialSections

open scoped BigOperators Matrix
open BlockGapCoordinates (ordinaryCost)
open CanonicalContactNormalization (ray)
open GaleNumeratorSection.Six (boundsCheck bits identity_of_subset_checks)
open PrincipalPairClosed (RawGap)
open SevenContactTarget (positiveSupport)
open SixSectionData (axes terms)
open SpectralOrbit (Unitary4)
open BlockGapRelabel (Mat)

private theorem identity (j : Fin 103) (hb : boundsCheck j = true)
    (hc : ∀ r, GaleNumeratorSection.fastCheck (axes j) (terms j) (GalePeelingCheck.weights r) bits = true) :
    GaleNumeratorBudget.SectionIdentity (axes j) (fun x => SectionPolynomial.value x (terms j)) := by
  intro x
  apply identity_of_subset_checks GalePeelingCheck.weights GalePeelingCheck.separatesSubsets _ j hb _ x
  · intro r
    fin_cases r <;> decide +kernel
  · exact hc

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem bounds17 : boundsCheck 17 = true := by
  exact GaleNumeratorSection.Six.allBounds 17

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem comparisons17 (r : Fin 2) :
    GaleNumeratorSection.fastCheck (axes 17) (terms 17) (GalePeelingCheck.weights r) bits = true := by
  exact GaleNumeratorSection.Six.Peeling.comparison_checked 17 r

theorem identity17 : GaleNumeratorBudget.SectionIdentity (axes 17)
    (fun x => SectionPolynomial.value x (terms 17)) := identity 17 bounds17 comparisons17

theorem row17 : ThreePrincipalPairFullSupport.RawFull {0,1,3,4,7,9} := by
  have he : Finset.univ.map (axes 17) = ({0,1,3,4,7,9} : Finset (Fin 13)) := by decide +kernel
  exact he ▸ ThreePrincipalPairFullSupport.of_section 17 identity17
    (fun U x hx hc => SparseSpecialProjected.row17_pos U x (fun i => (hx i).le) hc)

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem bounds21 : boundsCheck 21 = true := by
  exact GaleNumeratorSection.Six.allBounds 21

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem comparisons21 (r : Fin 2) :
    GaleNumeratorSection.fastCheck (axes 21) (terms 21) (GalePeelingCheck.weights r) bits = true := by
  exact GaleNumeratorSection.Six.Peeling.comparison_checked 21 r

theorem identity21 : GaleNumeratorBudget.SectionIdentity (axes 21)
    (fun x => SectionPolynomial.value x (terms 21)) := identity 21 bounds21 comparisons21

theorem row21 : ThreePrincipalPairFullSupport.RawFull {0,1,3,4,9,10} := by
  have he : Finset.univ.map (axes 21) = ({0,1,3,4,9,10} : Finset (Fin 13)) := by decide +kernel
  exact he ▸ ThreePrincipalPairFullSupport.of_section 21 identity21
    SparseSpecialSingleton.evaluate_pos_interior

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem bounds22 : boundsCheck 22 = true := by
  exact GaleNumeratorSection.Six.allBounds 22

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem comparisons22 (r : Fin 2) :
    GaleNumeratorSection.fastCheck (axes 22) (terms 22) (GalePeelingCheck.weights r) bits = true := by
  exact GaleNumeratorSection.Six.Peeling.comparison_checked 22 r

theorem identity22 : GaleNumeratorBudget.SectionIdentity (axes 22)
    (fun x => SectionPolynomial.value x (terms 22)) := identity 22 bounds22 comparisons22

theorem row22 : ThreePrincipalPairFullSupport.RawFull {0,1,3,4,9,11} := by
  have he : Finset.univ.map (axes 22) = ({0,1,3,4,9,11} : Finset (Fin 13)) := by decide +kernel
  exact he ▸ ThreePrincipalPairFullSupport.of_section 22 identity22
    (fun U x hx hc => CompactMixedCap.evaluate_pos_of_face
      FiveSectionProjection.evaluate_pos_two_principals_ccf U x (fun i => (hx i).le) hc)

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem bounds26 : boundsCheck 26 = true := by
  exact GaleNumeratorSection.Six.allBounds 26

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem comparisons26 (r : Fin 2) :
    GaleNumeratorSection.fastCheck (axes 26) (terms 26) (GalePeelingCheck.weights r) bits = true := by
  exact GaleNumeratorSection.Six.Peeling.comparison_checked 26 r

theorem identity26 : GaleNumeratorBudget.SectionIdentity (axes 26)
    (fun x => SectionPolynomial.value x (terms 26)) := identity 26 bounds26 comparisons26

theorem row26 : ThreePrincipalPairFullSupport.RawFull {0,1,3,6,7,9} := by
  have he : Finset.univ.map (axes 26) = ({0,1,3,6,7,9} : Finset (Fin 13)) := by decide +kernel
  exact he ▸ ThreePrincipalPairFullSupport.of_section 26 identity26
    (fun U x hx hc => SparseSpecialCompression.evaluate_pos U x (fun i => (hx i).le) hc)

open scoped BigOperators Matrix

private def supportCode (S : Finset (Fin 13)) : ℕ := ∑ i ∈ S, (2 : ℕ)^(12-i.val)

private def revIndex : Fin 13 ↪ ℕ := Fin.revPerm.toEmbedding.trans Fin.valEmbedding

private theorem code_eq_sum (S : Finset (Fin 13)) :
    supportCode S = ∑ i ∈ S.map revIndex, (2 : ℕ)^i := by
  rw [supportCode, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro i _
  simp [revIndex, Fin.val_rev]

private theorem code_injective : Function.Injective supportCode := by
  intro S T h
  apply Finset.map_injective revIndex
  apply Finset.geomSum_injective (by decide : 2 ≤ 2)
  simpa only [← code_eq_sum] using h

theorem allSupports (V : Unitary4) (A : Mat) (M μ : ℝ) (x : Fin 13 → ℝ)
    (hA : A.rank ≤ 2) (hμ : 0 < μ) (hx : ∀ i, 0 ≤ x i) (hg : RawGap A M μ x)
    (hn : (∑ s, ray s * weight V s) < 0) (hs : supportCode (positiveSupport x) ∈ [6952,6924,6922,6760]) :
    -(∑ s, ray s * weight V s) ≤ ∑ i, x i * ordinaryCost (weight V) i := by
  change supportCode (Finset.univ.filter (fun i : Fin 13 => 0 < x i)) ∈
    [6952,6924,6922,6760] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with h | h | h | h
  · have he : (Finset.univ.filter (fun i : Fin 13 => 0 < x i)) = {0,1,3,4,7,9} :=
      code_injective (h.trans (by decide +kernel))
    exact row17 V A M μ x hA hμ hx hg hn he
  · have he : (Finset.univ.filter (fun i : Fin 13 => 0 < x i)) = {0,1,3,4,9,10} :=
      code_injective (h.trans (by decide +kernel))
    exact row21 V A M μ x hA hμ hx hg hn he
  · have he : (Finset.univ.filter (fun i : Fin 13 => 0 < x i)) = {0,1,3,4,9,11} :=
      code_injective (h.trans (by decide +kernel))
    exact row22 V A M μ x hA hμ hx hg hn he
  · have he : (Finset.univ.filter (fun i : Fin 13 => 0 < x i)) = {0,1,3,6,7,9} :=
      code_injective (h.trans (by decide +kernel))
    exact row26 V A M μ x hA hμ hx hg hn he

end OMA.MDO4.SparseSpecialSections
