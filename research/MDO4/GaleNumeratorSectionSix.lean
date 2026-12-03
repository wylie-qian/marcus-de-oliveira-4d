import MDO4.GaleNumeratorSectionFast
import MDO4.GaleSectionWeights
import MDO4.SixSectionData

/-! A common checked identity for the 103 physical six-axis sections. -/
namespace OMA.MDO4.GaleNumeratorSection.Six

open GaleHeightNumerator (numerator)
open GaleMatchingCoordinates (extend)
open GalePackedHomogeneous (checkShifted)
open GaleSectionWeights (weights)
open SixSectionData (axes terms)

/-- All six-axis checks use the same power-of-two radix. -/
def bits : ℕ := 69

/-- The table homogenizes to degree nine and the numerator comparison fits the radix. -/
def boundsCheck (j : Fin 103) : Bool :=
  fitsDegree (terms j) &&
    decide (fastMass (axes j) + comparisonMass (axes j) (terms j) < 2^bits)

/-- One comparison of the actual ten-degree numerator with the original signed table. -/
def projectionCheck (j : Fin 103) (r : Fin 4) : Bool :=
  fastCheck (axes j) (terms j) (weights r) bits

def checkRow (j : Fin 103) : Bool :=
  boundsCheck j && (List.finRange 4).all (projectionCheck j)

private theorem last_zero (r : Fin 4) : weights r (Fin.last 6)=0 := by
  revert r
  decide +kernel

theorem identity_of_split_checks (j : Fin 103) (hb : boundsCheck j = true)
    (hp : ∀ r, projectionCheck j r = true) (x : Fin 6 → ℝ) :
    numerator (sectionGap (axes j) x) =
      (-12:ℝ)*12^10*extend (sectionGap (axes j) x) 2*SectionPolynomial.value x (terms j) := by
  simp only [boundsCheck, Bool.and_eq_true, decide_eq_true_eq, fastMass_eq, comparisonMass_eq] at hb
  apply real_identity_of_checks _ _ hb.1 _ GaleSectionWeights.isolates bits _ x
  intro r
  exact checkShifted_of_fastCheck _ _ _ _ (last_zero r) hb.1 hb.2 (hp r)

/-- A kernel-checked Boolean comparison certifies the identity at every real section point. -/
theorem identity_of_checkedRow (j : Fin 103) (h : checkRow j = true) (x : Fin 6 → ℝ) :
    numerator (sectionGap (axes j) x) =
      (-12:ℝ)*12^10*extend (sectionGap (axes j) x) 2*SectionPolynomial.value x (terms j) := by
  simp only [checkRow, Bool.and_eq_true, List.all_eq_true] at h
  exact identity_of_split_checks j h.1 (fun r => h.2 r (List.mem_finRange r)) x

end OMA.MDO4.GaleNumeratorSection.Six
