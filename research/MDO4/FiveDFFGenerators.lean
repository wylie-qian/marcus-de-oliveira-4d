import MDO4.FiveDFFCosts

/-! Polynomial generators shared by the projected six-axis DCF/DFF slopes. -/
namespace OMA.MDO4.FiveDFFGenerators

open scoped Matrix
open SectionExpression (Expr)
open FiveChamberCertificate (constant coordinate sub constant_value coordinate_value sub_value)
open FiveChamberCoordinates (power power_value)

private def dcfMap : Fin 3 → Fin 5 := ![0,2,3]

private def crossed (a f g : Expr 5) : Expr 5 :=
  .add (.mul (.add (constant 1) f) (.add (constant 1) g))
    (.mul a (sub (constant 1) (.mul f g)))

private def spectral (a f g : Expr 5) : Expr 5 :=
  let P := .add (.add (power a 2) a) (constant 1)
  let Q := sub (.add (constant 1) a) (.mul (constant 2) (power a 2))
  .add (.add (.mul P (.add f g)) (.add (constant 1) a)) (.mul Q (.mul f g))

@[simp] private theorem crossed_value (a f g : Expr 5) (x : Fin 5 → ℝ) :
    (crossed a f g).value x = FiveChamberCosts.crossed (a.value x) (f.value x) (g.value x) := by
  simp only [crossed,Expr.value,FiveChamberCosts.crossed,sub_value,constant_value,Int.cast_one]

@[simp] private theorem spectral_value (a f g : Expr 5) (x : Fin 5 → ℝ) :
    (spectral a f g).value x = FiveFractionalBudget.spectralDff (a.value x) (f.value x) (g.value x) := by
  simp only [spectral,Expr.value,power_value,sub_value,constant_value,Int.cast_one,Int.cast_ofNat,
    FiveFractionalBudget.spectralDff]
  ring

private def analytic : Fin 5 → Expr 5 :=
  let a := coordinate 0
  let f := coordinate 3
  let g := coordinate 4
  let gs := Expr.add g (coordinate 2)
  ![FiveChamberGenerators.dcf dcfMap, crossed a f g, spectral a f g, crossed a f gs, spectral a f gs]

private def pairs : Fin 15 → Fin 6 × Fin 6 := ![
  (0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),
  (2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]

private def entry (i : Fin 6) : Expr 5 := if h : i.val < 5 then coordinate ⟨i.val,h⟩ else constant 1

private def square (i : Fin 15) : Expr 5 :=
  power (sub (entry (pairs i).1) (entry (pairs i).2)) 2

/-- Five cost inequalities followed by all pairwise squared coordinate differences, including the constant one. -/
def generator (j : Fin 20) : Expr 5 :=
  Fin.addCases (motive := fun _ : Fin (5+15) => Expr 5) analytic square j

theorem generator_nonneg (z : Fin 5 → ℝ) (h : FiveDFFCosts.Signs z) (j : Fin 20) :
    0 ≤ (generator j).value z := by
  refine Fin.addCases (motive := fun j : Fin (5+15) => 0 ≤ (generator j).value z) ?_ ?_ j
  · intro i
    rw [generator,Fin.addCases_left]
    fin_cases i
    · change 0 ≤ (FiveChamberGenerators.dcf dcfMap).value z
      rw [FiveChamberGenerators.dcf_value]
      exact h.joint_nonneg
    · change 0 ≤ (crossed (coordinate 0) (coordinate 3) (coordinate 4)).value z
      simpa only [crossed_value,coordinate_value] using h.crossed_pos.le
    · change 0 ≤ (spectral (coordinate 0) (coordinate 3) (coordinate 4)).value z
      simpa only [spectral_value,coordinate_value] using h.spectral_pos.le
    · change 0 ≤ (crossed (coordinate 0) (coordinate 3) (.add (coordinate 4) (coordinate 2))).value z
      simpa only [crossed_value,coordinate_value,Expr.value] using h.shifted_pos.le
    · change 0 ≤ (spectral (coordinate 0) (coordinate 3) (.add (coordinate 4) (coordinate 2))).value z
      simpa only [spectral_value,coordinate_value,Expr.value] using h.shifted_spectral_pos.le
  · intro i
    rw [generator,Fin.addCases_right]
    simp only [square,power_value]
    exact sq_nonneg _

end OMA.MDO4.FiveDFFGenerators
