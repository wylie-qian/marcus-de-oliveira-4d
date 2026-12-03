import MDO4.CompactChamberTable
import MDO4.FiveChamberGenerators
import MDO4.FiveSectionData

/-! Direct positivity for section 43 from squares and products of elementary unitary inequalities. -/
namespace OMA.MDO4.PrincipalFiveElementary43

open scoped BigOperators Matrix
open SectionExpression (Expr)
open SectionFactorBudget (PositiveOnBudget)
open SectionPolynomial (Term)
open FiveChamberGenerators
open FiveSectionData (axes terms)
open CompactChamberTable (Certificate constTable)

set_option Elab.async false
set_option maxRecDepth 140000
set_option maxHeartbeats 0

private def coefficientTable (l : List (ℤ × ℕ)) : List (Term 5) :=
  l.map fun (a, k) => ⟨a, fun i => (k >>> (4*i.val)) &&& 15⟩

private def projection43_1 : Fin 3 ↪ Fin 5 := ⟨![0,1,3], by decide +kernel⟩
private def projection43_2 : Fin 3 ↪ Fin 5 := ⟨![0,2,4], by decide +kernel⟩
private def projection43_3 : Fin 3 ↪ Fin 5 := ⟨![0,3,4], by decide +kernel⟩

private def atoms : Fin 4 → Expr 5 := ![differenceSquare 3 4 1 1,dcf projection43_1,dcf projection43_2,crossed projection43_3]
private def generators : Fin 6 → Expr 5 := ![atoms 0,atoms 1,atoms 2,atoms 3,.mul (atoms 1) (atoms 3),.mul (atoms 2) (atoms 3)]
private def strict (i : Fin 6) : Bool := decide (i = 3)

private def certificate0 : Certificate 5 6 :=
  ⟨terms 43, constTable 2,
    ![(coefficientTable [(2,2),(1,258),(1,18),(2,274)]),(coefficientTable [(2,4368),(2,69904),(2,4624),(2,32),(4,65568),(2,131104),(4,288),(4,65824),(2,544),(2,70145)]),(coefficientTable [(2,512),(4,4608),(2,8704),(2,65808),(2,69904),(4,528),(4,4624),(2,65824),(2,544),(2,4369),(2,4129),(2,69665),(2,4385)]),(coefficientTable [(2,0),(2,65536),(2,4096),(2,69632),(2,69904),(2,65537),(2,4097),(4,69633),(4,4353),(2,69889),(2,4609),(4,65553),(2,69649),(2,65809),(2,4369),(2,69905),(2,65569)]),(coefficientTable [(2,16),(2,65552),(2,272)]),(coefficientTable [(2,256),(2,4352),(2,272)])], [], 0, ![2,3,3,2,2], 15⟩

private theorem checked0 : CompactChamberTable.check generators strict certificate0 = true := by
  decide +kernel

/-- Squares and genuine unitary cost bounds control the signed numerator. -/
theorem row43_pos : PositiveOnBudget (axes 43) (terms 43) := by
  intro U x hx hc
  have ha0 : 0 ≤ (atoms 0).value x :=
    differenceSquare_nonneg x 3 4 1 1
  have ha1 : 0 ≤ (atoms 1).value x :=
    dcf_nonneg U (axes 43) 0 projection43_1 (by decide +kernel) x hx hc
  have ha2 : 0 ≤ (atoms 2).value x :=
    dcf_nonneg U (axes 43) 16 projection43_2 (by decide +kernel) x hx hc
  have ha3 : 0 < (atoms 3).value x :=
    dff_pos U (axes 43) 0 projection43_3 (by decide +kernel) x hx hc
  have hg (i : Fin 6) : 0 ≤ (generators i).value x := by
    fin_cases i
    · exact ha0
    · exact ha1
    · exact ha2
    · exact ha3.le
    · exact mul_nonneg ha1 ha3.le
    · exact mul_nonneg ha2 ha3.le
  have hs (i : Fin 6) (hi : strict i = true) : 0 < (generators i).value x := by
    have hindex : i = 3 := of_decide_eq_true hi
    subst i
    exact ha3
  rw [SectionBudget.evaluate, SectionPolynomial.eval₂_polynomial]
  exact CompactChamberTable.section_pos generators strict certificate0 checked0 x hx hg hs

end OMA.MDO4.PrincipalFiveElementary43
