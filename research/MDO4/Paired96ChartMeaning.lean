import MDO4.Paired96ChartData

/-! Interpret the checked gauge as the real CCF chart with first weight one. -/
namespace OMA.MDO4.Paired96ChartMeaning

open Matrix SectionExpression
open FiveChamberCertificate (constant_value coordinate coordinate_value)
open Paired96ChartData (lambda linear total bound up down)
open scoped BigOperators

def weights (z : Fin 6 → ℝ) : Fin 4 → ℝ := Fin.cons 1 (z ∘ Fin.castAdd 3)
def crossed (z : Fin 6 → ℝ) : Fin 3 → ℝ := z ∘ Fin.natAdd 3

private theorem lambda_value (z : Fin 6 → ℝ) (i : Fin 4) : (lambda i).value z = weights z i := by
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [lambda,weights,constant_value]
  · simp [lambda,weights,Function.comp_apply,coordinate_value]

private theorem linear_value (v : Fin 4 → ℤ) (z : Fin 6 → ℝ) : (linear v).value z =
    ∑ i, weights z i*(v i : ℝ) := by
  simp [linear,Expr.value,constant_value,lambda_value,Fin.sum_univ_four]
  ring

private theorem total_value (z : Fin 6 → ℝ) : total.value z = Paired96Simplex.total (weights z) := by
  simp only [total,linear_value,Paired96Simplex.total,Int.cast_ofNat,Finset.mul_sum,mul_comm]

private theorem bound_value (c : Fin 4) (z : Fin 6 → ℝ) (i : Fin 3) :
    (linear (bound c i)).value z = Paired96Simplex.capNumerator c (weights z) i := by
  simp only [bound,linear_value,Paired96Simplex.capNumerator,Paired96Simplex.coordinate,
    Int.cast_add,Int.cast_natCast,mul_add,Finset.sum_add_distrib]

theorem numerator_value (c : Fin 4) (z : Fin 6 → ℝ) (i : Fin 6) :
    (up c i).value z = Paired96Simplex.numerator c (weights z) (crossed z) i := by
  refine Fin.addCases (m := 3) (n := 3) ?_ ?_ i
  · intro k
    simp only [up,Paired96Simplex.numerator,Fin.addCases_left,linear_value,Paired96Simplex.coordinate,
      Int.cast_natCast]
  · intro k
    simp only [up,Paired96Simplex.numerator,Fin.addCases_right]
    split <;> simp [Expr.value,total_value,crossed,coordinate_value]

theorem denominator_value (c : Fin 4) (z : Fin 6 → ℝ) (i : Fin 6) :
    (down c i).value z = Paired96Simplex.denominator c (weights z) (crossed z) i := by
  refine Fin.addCases (m := 3) (n := 3) ?_ ?_ i
  · intro k
    simp only [down,Paired96Simplex.denominator,Fin.addCases_left,linear_value,Paired96Simplex.total,
      Paired96Simplex.coordinate,Int.cast_sub,Int.cast_ofNat,Int.cast_natCast,mul_sub,
      Finset.sum_sub_distrib,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  · intro k
    simp only [down,Paired96Simplex.denominator,Fin.addCases_right]
    split
    · have hlin : (linear (fun j => bound c k j-2)).value z =
          Paired96Simplex.capNumerator c (weights z) k-Paired96Simplex.total (weights z) := by
        rw [← bound_value,linear_value,linear_value,Paired96Simplex.total,Finset.mul_sum,
          ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        push_cast
        ring
      change ((linear (bound c k)).value z) +
        (linear (fun j => bound c k j-2)).value z * (coordinate (Fin.natAdd 3 k)).value z = _
      rw [bound_value,hlin,coordinate_value]
      rfl
    · simp [constant_value]

end OMA.MDO4.Paired96ChartMeaning
