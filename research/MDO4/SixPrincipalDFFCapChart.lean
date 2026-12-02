import MDO4.SixPrincipalDFFCapParameters
import MDO4.LaurentSection

/-! Two rational charts for the pivot coefficient and the principal compression. -/
namespace OMA.MDO4.SixPrincipalDFFCapChart

open scoped BigOperators Matrix
open SectionExpression (Expr)
open LaurentSection (Chart Represents scalarProduct)
open FiveChamberCertificate (constant coordinate constant_value coordinate_value)
open SixPrincipalDFFCapParameters (pivotFirst enlarged)

private def factor (small : Bool) : Fin 8 → Expr 6 :=
  let s := coordinate 0
  let r := Expr.add (constant 1) s
  let S := Expr.add (coordinate 1) (coordinate 2)
  let D := if small then Expr.add r (.mul s S) else Expr.add (constant 1) (.mul r S)
  ![s,r,coordinate 1,coordinate 2,coordinate 3,coordinate 4,coordinate 5,D]

private def single (i : Fin 8) (j : Fin 8) : ℕ := if j = i then 1 else 0

/-- The original and enlarged points share one list of clearing factors. -/
def chart (small projected : Bool) : Chart 6 6 8 := ⟨factor small,
  fun i j => if i = 0 then single (if small then 0 else 1) j else
    single i.succ.castSucc j + if small && !projected then single 1 j else 0,
  fun i j => if i = 0 then (if small then single 1 j else 0) else
    if projected then 0 else single 7 j⟩

private def r (z : Fin 6 → ℝ) : ℝ := 1+z 0
private noncomputable def a (small : Bool) (z : Fin 6 → ℝ) : ℝ := if small then z 0/r z else r z
private noncomputable def delta (small : Bool) (z : Fin 6 → ℝ) : ℝ := 1+a small z*(z 1+z 2)
private def top (small : Bool) (z : Fin 6 → ℝ) : ℝ :=
  if small then r z+z 0*(z 1+z 2) else 1+r z*(z 1+z 2)

private theorem r_pos {z : Fin 6 → ℝ} (hz : ∀ i, 0 ≤ z i) : 0 < r z := by
  have := hz 0
  unfold r
  positivity

private theorem a_nonneg (small : Bool) {z : Fin 6 → ℝ} (hz : ∀ i, 0 ≤ z i) : 0 ≤ a small z := by
  cases small
  · exact (r_pos hz).le
  · exact div_nonneg (hz 0) (r_pos hz).le

private theorem delta_pos (small : Bool) {z : Fin 6 → ℝ} (hz : ∀ i, 0 ≤ z i) : 0 < delta small z := by
  unfold delta
  have := a_nonneg small hz
  have := hz 1
  have := hz 2
  positivity

private theorem top_formula (small : Bool) {z : Fin 6 → ℝ} (hz : ∀ i, 0 ≤ z i) :
    top small z = (if small then r z else 1)*delta small z := by
  cases small
  · simp [top,delta,a]
  · simp only [top,delta,a,if_true]
    field_simp [(r_pos hz).ne']

private noncomputable def point (small projected : Bool) (z : Fin 6 → ℝ) (i : Fin 6) : ℝ :=
  if i = 0 then a small z else if projected then z i else z i/delta small z

set_option maxHeartbeats 4000000 in
private theorem nums (small projected : Bool) (z : Fin 6 → ℝ) (i : Fin 6) :
    scalarProduct (chart small projected) z ((chart small projected).numerator i) =
      if i = 0 then (if small then z 0 else r z) else
        z i * (if small && !projected then r z else 1) := by
  cases small <;> cases projected <;> fin_cases i <;>
    simp [scalarProduct,chart,factor,single,r,Expr.value,Fin.prod_univ_succ,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
      Matrix.cons_val_four] <;> apply mul_comm

set_option maxHeartbeats 4000000 in
private theorem dens (small projected : Bool) (z : Fin 6 → ℝ) (i : Fin 6) :
    scalarProduct (chart small projected) z ((chart small projected).denominator i) =
      if i = 0 then (if small then r z else 1) else (if projected then 1 else top small z) := by
  cases small <;> cases projected <;> fin_cases i <;>
    simp [scalarProduct,chart,factor,single,top,r,Expr.value,Matrix.cons_val_zero,Matrix.cons_val_one]

private theorem represents (small projected : Bool) (z : Fin 6 → ℝ) (hz : ∀ i, 0 ≤ z i) :
    Represents (chart small projected) (point small projected z) z := by
  have hr := r_pos hz
  have hd := delta_pos small hz
  have htop : 0 < top small z := by
    rw [top_formula small hz]
    exact mul_pos (by split <;> positivity) hd
  refine ⟨?_,?_⟩
  · intro i
    rw [dens]
    split
    · split <;> positivity
    · split <;> positivity
  · intro i
    rw [nums,dens]
    by_cases hi : i = 0
    · cases small <;> simp [point,hi,a,hr.ne']
    · cases small <;> cases projected <;>
        simp [point,hi,top_formula _ hz,mul_comm,mul_left_comm] <;> field_simp [hd.ne']

/-- Every clearing power of the two positive factors preserves strict signs. -/
def clearing (R D : ℕ) : Fin 8 → ℕ := ![0,R,0,0,0,0,0,D]

set_option maxHeartbeats 4000000 in
theorem clearing_pos (small projected : Bool) (R D : ℕ) (z : Fin 6 → ℝ) (hz : ∀ i, 0 ≤ z i) :
    0 < scalarProduct (chart small projected) z (clearing R D) := by
  have hr := r_pos hz
  have hd := delta_pos small hz
  have htop : 0 < top small z := by
    rw [top_formula small hz]
    exact mul_pos (by split <;> positivity) hd
  have h : scalarProduct (chart small projected) z (clearing R D) = (r z)^R*(top small z)^D := by
    cases small <;> simp [scalarProduct,chart,factor,clearing,r,top,Expr.value,Fin.prod_univ_succ]
  rw [h]
  positivity

/-- The chart realizes both the original and enlarged coefficients on all coordinate faces. -/
theorem exists_chart (small : Bool) (x : Fin 6 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hu : 0 < 1-x 2*(x 0+x 1)) (hregion : if small then x 2 < 1 else 1 ≤ x 2) :
    ∃ z, (∀ i, 0 ≤ z i) ∧ Represents (chart small false) (pivotFirst x) z ∧
      Represents (chart small true) (enlarged x) z := by
  let u := 1-x 2*(x 0+x 1)
  let p := enlarged x
  let s := if small then x 2/(1-x 2) else x 2-1
  let z : Fin 6 → ℝ := ![s,p 1,p 2,p 3,p 4,p 5]
  have hu' : 0 < u := hu
  have hS : 0 ≤ s := by
    cases small
    · exact sub_nonneg.mpr hregion
    · exact div_nonneg (hx 2) (sub_pos.mpr hregion).le
  have hz : ∀ i, 0 ≤ z i := by
    intro i
    fin_cases i <;> first | exact hS | exact div_nonneg (hx _) hu'.le
  have hA : a small z = x 2 := by
    cases small
    · change 1+(x 2-1) = x 2
      ring
    · have hR : 0 < 1-x 2 := sub_pos.mpr hregion
      change (x 2/(1-x 2))/(1+x 2/(1-x 2)) = x 2
      have hr0 : 0 < 1+x 2/(1-x 2) := r_pos hz
      apply (div_eq_iff hr0.ne').2
      field_simp [hR.ne']
      ring
  have hD : delta small z = 1/u := by
    unfold delta
    rw [hA]
    change 1+x 2*(x 0/u+x 1/u) = 1/u
    field_simp [hu'.ne']
    dsimp only [u]
    ring
  refine ⟨z,hz,?_,?_⟩
  · have he : point small false z = pivotFirst x := by
      have hdiv (y : ℝ) : y/u/(1/u) = y := by field_simp [hu'.ne']
      funext i
      fin_cases i
      · exact hA
      all_goals
        change _ / delta small z = _
        rw [hD]
        exact hdiv _
    rw [← he]
    exact represents small false z hz
  · have he : point small true z = enlarged x := by
      funext i
      fin_cases i
      · exact hA
      all_goals rfl
    rw [← he]
    exact represents small true z hz

end OMA.MDO4.SixPrincipalDFFCapChart
