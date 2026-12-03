import MDO4.PrincipalCrossedGroups
import MDO4.PrincipalCrossedSectionChecks
import MDO4.ThreePrincipalPairFullSupport
import MDO4.DisjointConeRow24
import MDO4.DisjointConeRow28

/-! The two full disjoint-cone sections in the sparse two-principal family. -/
namespace OMA.MDO4.TwoPrincipalDisjointInterior

open GaleNumeratorSection.Six (boundsCheck)
open GaleNumeratorSection.Six.Peeling (comparisonCheck)
open PrincipalCrossedCover (code code_injective)
open PrincipalCrossedGroups (RawBudget)
open SevenContactTarget (positiveSupport)
open SixSectionData (axes terms)

private def row : Fin 2 → Fin 103 := ![24,28]

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem bounds (i : Fin 2) : boundsCheck (row i) = true := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem comparisons (i a : Fin 2) : comparisonCheck (row i) a = true := by
  fin_cases i <;> fin_cases a <;> decide +kernel

private theorem identity (i : Fin 2) : GaleNumeratorBudget.SectionIdentity (axes (row i))
    (fun x => SectionPolynomial.value x (terms (row i))) :=
  PrincipalCrossedSectionChecks.identity (row i) (bounds i) (comparisons i)

theorem budget : RawBudget (fun S => code S ∈ [6915,6732]) := by
  intro V A M μ x hA hμ hx hg hn hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with h | h
  · have hS : positiveSupport x = Finset.univ.map (axes 24) :=
      code_injective (h.trans (by decide +kernel))
    exact ThreePrincipalPairFullSupport.of_section 24 (identity 0) DisjointConeRow24.evaluate_pos
      V A M μ x hA hμ hx hg hn hS
  · have hS : positiveSupport x = Finset.univ.map (axes 28) :=
      code_injective (h.trans (by decide +kernel))
    exact ThreePrincipalPairFullSupport.of_section 28 (identity 1) DisjointConeRow28.evaluate_pos
      V A M μ x hA hμ hx hg hn hS

end OMA.MDO4.TwoPrincipalDisjointInterior
