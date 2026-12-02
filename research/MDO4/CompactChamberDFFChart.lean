import MDO4.CompactChamberTable
import MDO4.PrincipalNumerator
import MDO4.ProjectiveSection

/-! Check a projected slope from the original six-axis coefficients. -/

namespace OMA.MDO4.CompactChamberDFFChart

open scoped BigOperators
open ProjectiveSection (Chart Represents homogeneousNumerator homogeneousNumerator_value)
open PrincipalNumerator (Coordinates denominator denominator_value)
open SectionExpression (Expr)
open SectionPolynomial (Term value)
open FiveChamberCertificate (coordinate coordinate_value)
open CompactChamberTable (Certificate checkExpression expression_pos)

def slice (keep : Fin 5 → Fin 6) (drop : Fin 6) (k : ℕ) (q : List (Term 6)) : List (Term 5) :=
  (q.filter fun t => t.powers drop == k).map fun t => ⟨t.coefficient, t.powers ∘ keep⟩

def denominatorTable : List (Term 5) :=
  [⟨1, fun _ => 0⟩, ⟨1, fun i => if i = 0 ∨ i = 1 then 1 else 0⟩]

def chart : Chart 5 where
  denominator := denominator
  numerator i := if i = 0 then .mul denominator (coordinate i) else coordinate i

private theorem represents (x z : Fin 5 → ℝ) (u : ℝ) (h : Coordinates x z u) : Represents chart x z := by
  have hu : u * denominator.value z = 1 := by rw [denominator_value]; exact h.inverse
  have hd : 0 < denominator.value z :=
    (mul_pos_iff_of_pos_left h.slack_pos).mp (hu.symm ▸ zero_lt_one)
  refine ⟨hd, ?_⟩
  intro i
  by_cases hi : i = 0
  · subst i
    simp [chart, Expr.value, ← h.first]
  · simp only [chart, hi, if_false, coordinate_value, h.scaled i hi]
    rw [← mul_assoc, mul_comm _ u, hu, one_mul]

/-- The table is read at a positive denominator and its numerator is certified by a packed cone check. -/
def check {n : ℕ} (D : ℕ) (g : Fin n → Expr 5) (c : Certificate 5 n) : Bool :=
  c.sectionTable.all (fun t => decide (∑ i, t.powers i ≤ D)) &&
    checkExpression (homogeneousNumerator chart D c.sectionTable) g (fun _ => false) c

theorem positive_of_check {n : ℕ} (D : ℕ) (g : Fin n → Expr 5) (c : Certificate 5 n)
    (hc : check D g c = true) (x z : Fin 5 → ℝ) (u : ℝ) (h : Coordinates x z u)
    (hz : ∀ i, 0 ≤ z i) (hg : ∀ i, 0 ≤ (g i).value z) : 0 < value x c.sectionTable := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  have hrep := represents x z u h
  have hp := expression_pos _ _ _ c hc.2 z hz hg (fun _ hs => by cases hs)
  rw [homogeneousNumerator_value chart x z hrep D _ hc.1] at hp
  exact (mul_pos_iff_of_pos_left (pow_pos hrep.1 D)).mp hp

end OMA.MDO4.CompactChamberDFFChart
