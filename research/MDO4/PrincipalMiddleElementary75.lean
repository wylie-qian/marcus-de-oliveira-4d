import MDO4.CompactChamberOrdered
import MDO4.PrincipalDenseCoded
import MDO4.GaleNumeratorSectionSixPeeling
import MDO4.GalePeelingCheck
import MDO4.SectionSupportTable

/-! Direct positivity for section 75 from squares and products of elementary unitary inequalities. -/
namespace OMA.MDO4.PrincipalMiddleElementary75

open scoped BigOperators Matrix
open SectionExpression (Expr)
open SectionFactorBudget (PositiveOnBudget)
open SectionPolynomial (Term)
open FiveChamberGenerators
open SixSectionData (axes terms)
open CompactChamberTable (Certificate constTable)

set_option Elab.async false
set_option maxRecDepth 140000
set_option maxHeartbeats 0

private def coefficientTable (l : List (ℤ × ℕ)) : List (Term 6) :=
  l.map fun (a, k) => ⟨a, fun i => (k >>> (4*i.val)) &&& 15⟩

private def projection75_7 : Fin 3 ↪ Fin 6 := ⟨![0,1,3], by decide +kernel⟩
private def projection75_8 : Fin 3 ↪ Fin 6 := ⟨![0,2,4], by decide +kernel⟩
private def projection75_9 : Fin 3 ↪ Fin 6 := ⟨![0,3,4], by decide +kernel⟩
private def projection75_10 : Fin 3 ↪ Fin 6 := ⟨![5,1,2], by decide +kernel⟩

private def atoms : Fin 11 → Expr 6 := ![differenceSquare 0 1 1 1,differenceSquare 0 2 1 1,differenceSquare 0 3 1 1,differenceSquare 0 4 1 1,differenceSquare 1 2 1 1,differenceSquare 1 4 1 1,differenceSquare 3 4 1 1,dcf projection75_7,dcf projection75_8,crossed projection75_9,crossed projection75_10]
private def generators : Fin 17 → Expr 6 := ![atoms 0,atoms 1,atoms 2,atoms 3,atoms 4,atoms 5,atoms 6,atoms 7,atoms 8,atoms 9,.mul (atoms 6) (atoms 10),.mul (atoms 7) (atoms 9),.mul (atoms 7) (atoms 10),.mul (atoms 8) (atoms 9),.mul (atoms 8) (atoms 10),.mul (atoms 9) (atoms 10),atoms 10]
private def strict (i : Fin 17) : Bool := decide (i = 9 ∨ i = 16)

private def certificate0 : Certificate 6 17 :=
  ⟨terms 75, constTable 4,
    ![(coefficientTable [(1,2105344)]),(coefficientTable [(1,2228224)]),(coefficientTable [(4,1179904)]),(coefficientTable [(4,1056784)]),(coefficientTable [(2,73986),(2,135186)]),(coefficientTable [(2,4626)]),(coefficientTable [(4,1048850),(2,530),(2,290)]),(coefficientTable [(4,1183744),(4,69888),(4,1179664),(2,1052688),(12,1118224),(8,1183760),(6,4368),(2,2101520),(8,69904),(2,4624),(2,1053200),(4,32),(8,65568),(4,131104),(8,288),(8,65824),(4,544),(4,1179649),(4,1118465),(2,4369),(2,131105),(2,545)]),(coefficientTable [(4,1122304),(2,1114368),(12,1118464),(4,1057024),(8,1122560),(4,512),(8,4608),(4,8704),(4,69648),(6,65808),(2,2162960),(8,69904),(8,528),(8,4624),(2,65824),(2,1114400),(4,544),(4,1056769),(2,8705),(4,1118225),(2,65809)]),(coefficientTable [(4,0),(4,69632),(4,1118208),(4,69904),(8,69633),(12,1118209),(4,4353),(4,69889),(4,4609),(4,65553),(4,69649),(4,69905),(4,65569)]),(coefficientTable [(4,2)]),(coefficientTable [(4,0),(4,16),(4,65552)]),(coefficientTable [(2,1052672),(2,4352)]),(coefficientTable [(4,0),(4,256),(4,4352)]),(coefficientTable [(2,1114112),(2,65552)]),(coefficientTable [(4,65537),(4,4097)]),[]], [], 0, ![2,3,3,2,2,4], 18⟩

private theorem checked0 : CompactChamberOrdered.check 0 5 generators strict certificate0 = true := by
  decide +kernel

private def certificate1 : Certificate 6 17 :=
  ⟨terms 75, constTable 2,
    ![(coefficientTable [(1,2105344),(2,1057024),(1,1052944),(1,1053200),(1,1056769)]),(coefficientTable [(1,2228224),(2,1179664),(1,1114400),(1,1179649)]),[],(coefficientTable [(1,1056785)]),(coefficientTable [(1,2166784),(1,2232320),(1,2236416),(2,1122560),(2,1183760),(1,2167056)]),(coefficientTable [(1,2105600),(1,1053200),(1,2105345),(1,1049089)]),(coefficientTable [(2,1049120)]),(coefficientTable [(1,2101264),(1,1049089),(1,1052674)]),(coefficientTable [(2,2166784),(2,1118209),(1,1048609)]),[],[],[],[],[],[],[],(coefficientTable [(2,0),(2,1048576),(2,1114112),(2,1052672),(4,256),(2,1048832),(6,4352),(4,1052928),(2,1118464),(2,8448),(2,1057024),(2,1122560),(2,512),(4,4608),(1,1118720),(2,8704),(4,16),(2,1048592),(6,65552),(4,1114128),(2,131088),(2,1179664),(2,1118224),(2,1183760),(8,272),(2,1048848),(4,65808),(2,1114384),(4,4368),(2,1052944),(4,528),(4,4624),(2,32),(4,65568),(2,131104),(1,1118240),(4,288),(4,65824),(2,544),(2,1179649),(2,1056769),(2,8449),(2,131089)])], [], 0, ![4,3,3,2,2,2], 17⟩

private theorem checked1 : CompactChamberOrdered.check 5 0 generators strict certificate1 = true := by
  decide +kernel

/-- Squares and genuine unitary cost bounds control the signed numerator. -/
theorem row75_pos : PositiveOnBudget (axes 75) (terms 75) := by
  intro U x hx hc
  have ha0 : 0 ≤ (atoms 0).value x :=
    differenceSquare_nonneg x 0 1 1 1
  have ha1 : 0 ≤ (atoms 1).value x :=
    differenceSquare_nonneg x 0 2 1 1
  have ha2 : 0 ≤ (atoms 2).value x :=
    differenceSquare_nonneg x 0 3 1 1
  have ha3 : 0 ≤ (atoms 3).value x :=
    differenceSquare_nonneg x 0 4 1 1
  have ha4 : 0 ≤ (atoms 4).value x :=
    differenceSquare_nonneg x 1 2 1 1
  have ha5 : 0 ≤ (atoms 5).value x :=
    differenceSquare_nonneg x 1 4 1 1
  have ha6 : 0 ≤ (atoms 6).value x :=
    differenceSquare_nonneg x 3 4 1 1
  have ha7 : 0 ≤ (atoms 7).value x :=
    dcf_nonneg U (axes 75) 0 projection75_7 (by decide +kernel) x hx hc
  have ha8 : 0 ≤ (atoms 8).value x :=
    dcf_nonneg U (axes 75) 16 projection75_8 (by decide +kernel) x hx hc
  have ha9 : 0 < (atoms 9).value x :=
    dff_pos U (axes 75) 0 projection75_9 (by decide +kernel) x hx hc
  have ha10 : 0 < (atoms 10).value x :=
    ccf_pos U (axes 75) 2 projection75_10 (by decide +kernel) x hx hc
  have hg (i : Fin 17) : 0 ≤ (generators i).value x := by
    fin_cases i
    · exact ha0
    · exact ha1
    · exact ha2
    · exact ha3
    · exact ha4
    · exact ha5
    · exact ha6
    · exact ha7
    · exact ha8
    · exact ha9.le
    · exact mul_nonneg ha6 ha10.le
    · exact mul_nonneg ha7 ha9.le
    · exact mul_nonneg ha7 ha10.le
    · exact mul_nonneg ha8 ha9.le
    · exact mul_nonneg ha8 ha10.le
    · exact mul_nonneg ha9.le ha10.le
    · exact ha10.le
  have hs (i : Fin 17) (hi : strict i = true) : 0 < (generators i).value x := by
    have hindex : i = 9 ∨ i = 16 := of_decide_eq_true hi
    rcases hindex with rfl | rfl
    · exact ha9
    · exact ha10
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  rcases le_total (x 5) (x 0) with ho | ho
  · exact CompactChamberOrdered.section_pos 0 5 (by decide) generators strict certificate0 checked0 x hx ho hg hs
  · exact CompactChamberOrdered.section_pos 5 0 (by decide) generators strict certificate1 checked1 x hx ho hg hs

open BudgetSymmetry (BudgetOn)
open PrincipalDenseCoded (Raw code use_budget)
open GaleNumeratorSection.Six (boundsCheck bits identity_of_subset_checks)

private theorem bounds75 : boundsCheck 75 = true := by decide +kernel

private theorem comparison75 (r : Fin 2) :
    GaleNumeratorSection.fastCheck (axes 75) (terms 75) (GalePeelingCheck.weights r) bits = true := by
  fin_cases r <;> decide +kernel

private theorem identity75 : GaleNumeratorBudget.SectionIdentity (axes 75)
    (fun x => SectionPolynomial.value x (terms 75)) := by
  intro x
  apply identity_of_subset_checks GalePeelingCheck.weights GalePeelingCheck.separatesSubsets _ 75 bounds75 _ x
  · intro r
    fin_cases r <;> decide +kernel
  · exact comparison75

private theorem budget75 : BudgetOn (Finset.univ.map (axes 75)) :=
  GaleNumeratorBudget.budgetOn_of_positive_terms (axes 75) (Finset.Subset.refl _) (terms 75) identity75 row75_pos

private theorem code75 : code (Finset.univ.map (axes 75)) = 4750 := by decide +kernel

theorem budget : Raw [4750] := by
  intro V A M μ x hA hμ hx hg hn hcode
  exact use_budget budget75 V A M μ x hA hμ hx hg hn ((List.mem_singleton.mp hcode).trans code75.symm)



end OMA.MDO4.PrincipalMiddleElementary75
