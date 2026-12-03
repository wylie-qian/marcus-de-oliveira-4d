import MDO4.SparseCatalogCosts
import MDO4.ThreePrincipalPairFullSupport
import MDO4.GaleNumeratorSectionSixBounds
import MDO4.GaleNumeratorSectionSixPeeling
import MDO4.GaleNumeratorSectionSixPeelingComparisons
import MDO4.GalePeelingCheck
import Mathlib.Combinatorics.Colex

/-! Exact support budgets for the four sparse catalog groups. -/
namespace OMA.MDO4.SparseCatalogBudgets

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
private theorem bounds12 : boundsCheck 12 = true := by
  exact GaleNumeratorSection.Six.allBounds 12

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem comparisons12 (r : Fin 2) :
    GaleNumeratorSection.fastCheck (axes 12) (terms 12) (GalePeelingCheck.weights r) bits = true := by
  exact GaleNumeratorSection.Six.Peeling.comparison_checked 12 r

private theorem row12 : ThreePrincipalPairFullSupport.RawFull {0,1,3,4,5,7} := by
  have he : Finset.univ.map (axes 12) = ({0,1,3,4,5,7} : Finset (Fin 13)) := by decide +kernel
  exact he ▸ ThreePrincipalPairFullSupport.of_section 12 (identity 12 bounds12 comparisons12)
    (fun U x hx hc => SparseCatalogCosts.row12 U x (fun i => (hx i).le) hc)

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem bounds13 : boundsCheck 13 = true := by
  exact GaleNumeratorSection.Six.allBounds 13

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem comparisons13 (r : Fin 2) :
    GaleNumeratorSection.fastCheck (axes 13) (terms 13) (GalePeelingCheck.weights r) bits = true := by
  exact GaleNumeratorSection.Six.Peeling.comparison_checked 13 r

private theorem row13 : ThreePrincipalPairFullSupport.RawFull {0,1,3,4,5,8} := by
  have he : Finset.univ.map (axes 13) = ({0,1,3,4,5,8} : Finset (Fin 13)) := by decide +kernel
  exact he ▸ ThreePrincipalPairFullSupport.of_section 13 (identity 13 bounds13 comparisons13)
    (fun U x hx hc => SparseCatalogCosts.row13 U x (fun i => (hx i).le) hc)

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem bounds15 : boundsCheck 15 = true := by
  exact GaleNumeratorSection.Six.allBounds 15

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem comparisons15 (r : Fin 2) :
    GaleNumeratorSection.fastCheck (axes 15) (terms 15) (GalePeelingCheck.weights r) bits = true := by
  exact GaleNumeratorSection.Six.Peeling.comparison_checked 15 r

private theorem row15 : ThreePrincipalPairFullSupport.RawFull {0,1,3,4,5,10} := by
  have he : Finset.univ.map (axes 15) = ({0,1,3,4,5,10} : Finset (Fin 13)) := by decide +kernel
  exact he ▸ ThreePrincipalPairFullSupport.of_section 15 (identity 15 bounds15 comparisons15)
    (fun U x hx hc => SparseCatalogCosts.row15 U x (fun i => (hx i).le) hc)

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem bounds16 : boundsCheck 16 = true := by
  exact GaleNumeratorSection.Six.allBounds 16

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem comparisons16 (r : Fin 2) :
    GaleNumeratorSection.fastCheck (axes 16) (terms 16) (GalePeelingCheck.weights r) bits = true := by
  exact GaleNumeratorSection.Six.Peeling.comparison_checked 16 r

private theorem row16 : ThreePrincipalPairFullSupport.RawFull {0,1,3,4,7,8} := by
  have he : Finset.univ.map (axes 16) = ({0,1,3,4,7,8} : Finset (Fin 13)) := by decide +kernel
  exact he ▸ ThreePrincipalPairFullSupport.of_section 16 (identity 16 bounds16 comparisons16)
    (fun U x hx hc => SparseCatalogCosts.row16 U x (fun i => (hx i).le) hc)

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem bounds19 : boundsCheck 19 = true := by
  exact GaleNumeratorSection.Six.allBounds 19

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem comparisons19 (r : Fin 2) :
    GaleNumeratorSection.fastCheck (axes 19) (terms 19) (GalePeelingCheck.weights r) bits = true := by
  exact GaleNumeratorSection.Six.Peeling.comparison_checked 19 r

private theorem row19 : ThreePrincipalPairFullSupport.RawFull {0,1,3,4,7,11} := by
  have he : Finset.univ.map (axes 19) = ({0,1,3,4,7,11} : Finset (Fin 13)) := by decide +kernel
  exact he ▸ ThreePrincipalPairFullSupport.of_section 19 (identity 19 bounds19 comparisons19)
    (fun U x hx hc => SparseCatalogCosts.row19 U x (fun i => (hx i).le) hc)

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem bounds20 : boundsCheck 20 = true := by
  exact GaleNumeratorSection.Six.allBounds 20

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem comparisons20 (r : Fin 2) :
    GaleNumeratorSection.fastCheck (axes 20) (terms 20) (GalePeelingCheck.weights r) bits = true := by
  exact GaleNumeratorSection.Six.Peeling.comparison_checked 20 r

private theorem row20 : ThreePrincipalPairFullSupport.RawFull {0,1,3,4,7,12} := by
  have he : Finset.univ.map (axes 20) = ({0,1,3,4,7,12} : Finset (Fin 13)) := by decide +kernel
  exact he ▸ ThreePrincipalPairFullSupport.of_section 20 (identity 20 bounds20 comparisons20)
    (fun U x hx hc => SparseCatalogCosts.row20 U x (fun i => (hx i).le) hc)

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem bounds27 : boundsCheck 27 = true := by
  exact GaleNumeratorSection.Six.allBounds 27

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem comparisons27 (r : Fin 2) :
    GaleNumeratorSection.fastCheck (axes 27) (terms 27) (GalePeelingCheck.weights r) bits = true := by
  exact GaleNumeratorSection.Six.Peeling.comparison_checked 27 r

private theorem row27 : ThreePrincipalPairFullSupport.RawFull {0,1,3,6,8,9} := by
  have he : Finset.univ.map (axes 27) = ({0,1,3,6,8,9} : Finset (Fin 13)) := by decide +kernel
  exact he ▸ ThreePrincipalPairFullSupport.of_section 27 (identity 27 bounds27 comparisons27)
    (fun U x hx hc => SparseCatalogCosts.row27 U x (fun i => (hx i).le) hc)

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem bounds29 : boundsCheck 29 = true := by
  exact GaleNumeratorSection.Six.allBounds 29

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem comparisons29 (r : Fin 2) :
    GaleNumeratorSection.fastCheck (axes 29) (terms 29) (GalePeelingCheck.weights r) bits = true := by
  exact GaleNumeratorSection.Six.Peeling.comparison_checked 29 r

private theorem row29 : ThreePrincipalPairFullSupport.RawFull {0,1,3,6,9,11} := by
  have he : Finset.univ.map (axes 29) = ({0,1,3,6,9,11} : Finset (Fin 13)) := by decide +kernel
  exact he ▸ ThreePrincipalPairFullSupport.of_section 29 (identity 29 bounds29 comparisons29)
    (fun U x hx hc => SparseCatalogCosts.row29 U x (fun i => (hx i).le) hc)

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem bounds30 : boundsCheck 30 = true := by
  exact GaleNumeratorSection.Six.allBounds 30

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem comparisons30 (r : Fin 2) :
    GaleNumeratorSection.fastCheck (axes 30) (terms 30) (GalePeelingCheck.weights r) bits = true := by
  exact GaleNumeratorSection.Six.Peeling.comparison_checked 30 r

private theorem row30 : ThreePrincipalPairFullSupport.RawFull {0,1,3,6,9,12} := by
  have he : Finset.univ.map (axes 30) = ({0,1,3,6,9,12} : Finset (Fin 13)) := by decide +kernel
  exact he ▸ ThreePrincipalPairFullSupport.of_section 30 (identity 30 bounds30 comparisons30)
    (fun U x hx hc => SparseCatalogCosts.row30 U x (fun i => (hx i).le) hc)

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

theorem batch1 (V : Unitary4) (A : Mat) (M μ : ℝ) (x : Fin 13 → ℝ)
    (hA : A.rank ≤ 2) (hμ : 0 < μ) (hx : ∀ i, 0 ≤ x i) (hg : RawGap A M μ x)
    (hn : (∑ s, ray s * weight V s) < 0) (hs : supportCode (positiveSupport x) ∈ [7072,6960]) :
    -(∑ s, ray s * weight V s) ≤ ∑ i, x i * ordinaryCost (weight V) i := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with h | h
  · have he : positiveSupport x = ({0,1,3,4,5,7} : Finset (Fin 13)) :=
      code_injective (h.trans (by decide +kernel))
    exact row12 V A M μ x hA hμ hx hg hn he
  · have he : positiveSupport x = ({0,1,3,4,7,8} : Finset (Fin 13)) :=
      code_injective (h.trans (by decide +kernel))
    exact row16 V A M μ x hA hμ hx hg hn he

theorem batch2 (V : Unitary4) (A : Mat) (M μ : ℝ) (x : Fin 13 → ℝ)
    (hA : A.rank ≤ 2) (hμ : 0 < μ) (hx : ∀ i, 0 ≤ x i) (hg : RawGap A M μ x)
    (hn : (∑ s, ray s * weight V s) < 0) (hs : supportCode (positiveSupport x) ∈ [7056,7044,6744]) :
    -(∑ s, ray s * weight V s) ≤ ∑ i, x i * ordinaryCost (weight V) i := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with h | h | h
  · have he : positiveSupport x = ({0,1,3,4,5,8} : Finset (Fin 13)) :=
      code_injective (h.trans (by decide +kernel))
    exact row13 V A M μ x hA hμ hx hg hn he
  · have he : positiveSupport x = ({0,1,3,4,5,10} : Finset (Fin 13)) :=
      code_injective (h.trans (by decide +kernel))
    exact row15 V A M μ x hA hμ hx hg hn he
  · have he : positiveSupport x = ({0,1,3,6,8,9} : Finset (Fin 13)) :=
      code_injective (h.trans (by decide +kernel))
    exact row27 V A M μ x hA hμ hx hg hn he

theorem batch3 (V : Unitary4) (A : Mat) (M μ : ℝ) (x : Fin 13 → ℝ)
    (hA : A.rank ≤ 2) (hμ : 0 < μ) (hx : ∀ i, 0 ≤ x i) (hg : RawGap A M μ x)
    (hn : (∑ s, ray s * weight V s) < 0) (hs : supportCode (positiveSupport x) ∈ [6946,6945]) :
    -(∑ s, ray s * weight V s) ≤ ∑ i, x i * ordinaryCost (weight V) i := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with h | h
  · have he : positiveSupport x = ({0,1,3,4,7,11} : Finset (Fin 13)) :=
      code_injective (h.trans (by decide +kernel))
    exact row19 V A M μ x hA hμ hx hg hn he
  · have he : positiveSupport x = ({0,1,3,4,7,12} : Finset (Fin 13)) :=
      code_injective (h.trans (by decide +kernel))
    exact row20 V A M μ x hA hμ hx hg hn he

theorem batch4 (V : Unitary4) (A : Mat) (M μ : ℝ) (x : Fin 13 → ℝ)
    (hA : A.rank ≤ 2) (hμ : 0 < μ) (hx : ∀ i, 0 ≤ x i) (hg : RawGap A M μ x)
    (hn : (∑ s, ray s * weight V s) < 0) (hs : supportCode (positiveSupport x) ∈ [6730,6729]) :
    -(∑ s, ray s * weight V s) ≤ ∑ i, x i * ordinaryCost (weight V) i := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with h | h
  · have he : positiveSupport x = ({0,1,3,6,9,11} : Finset (Fin 13)) :=
      code_injective (h.trans (by decide +kernel))
    exact row29 V A M μ x hA hμ hx hg hn he
  · have he : positiveSupport x = ({0,1,3,6,9,12} : Finset (Fin 13)) :=
      code_injective (h.trans (by decide +kernel))
    exact row30 V A M μ x hA hμ hx hg hn he

end OMA.MDO4.SparseCatalogBudgets
