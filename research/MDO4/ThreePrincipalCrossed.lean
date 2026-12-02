import MDO4.PrincipalCharts
import MDO4.FiveSectionData
import MDO4.SixDisjointCosts

/-! Compress two principal masses while retaining the two crossed masses on the same unitary. -/
namespace OMA.MDO4.ThreePrincipalCrossed

open scoped BigOperators Matrix
open SectionExpression (Expr)
open ProjectiveSection (Chart Represents)
open FiveChamberCertificate (constant coordinate constant_value coordinate_value)
open SpectralOrbit (Unitary4)
open CanonicalMatrixBudget (canonicalObstruction unitary_principal_product)
open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg expectation exceptional)
open BudgetSymmetry (stabilizerUnitary ordinaryCost_stabilizer exceptional_stabilizer)

def small (i : Fin 6) : Chart 3 := PrincipalCharts.three i.castSucc

/-- If the distinguished coefficient is below one, the other six principal charts suffice. -/
theorem small_cover (x : Fin 3 → ℝ) (h : x 2 < 1)
    (cover : ∃ j y, (∀ i, 0 ≤ y i) ∧ Represents (PrincipalCharts.three j) x y) :
    ∃ i y, (∀ k, 0 ≤ y k) ∧ Represents (small i) x y := by
  obtain ⟨j,y,hy,hrep⟩ := cover
  by_cases hj : j.val < 6
  · exact ⟨⟨j.val,hj⟩,y,hy,hrep⟩
  · have he : j = 6 := Fin.ext (by omega)
    subst j
    change Represents (PrincipalCharts.large 2) x y at hrep
    have hnum := hrep.2 2
    change (Expr.mul (.add (constant 1) (coordinate 2))
      (PrincipalCharts.large 2).denominator).value y = _ at hnum
    simp only [Expr.value,constant_value,coordinate_value,Int.cast_one] at hnum
    have hx : 1+y 2 = x 2 := mul_right_cancel₀ hrep.1.ne' (hnum.trans (mul_comm _ _))
    linarith only [h,hx,hy 2]

private def pivot : Expr 5 := .add (constant 1) (coordinate 2)
private def total : Expr 5 := .add (.add (constant 1) (coordinate 0)) (coordinate 1)

/-- With coordinates X,Y,s,D,E the common denominator is (1+s)(1+X+Y). -/
def large : Chart 5 :=
  let den := Expr.mul pivot total
  ⟨den, ![coordinate 0,coordinate 1,.mul pivot den,.mul pivot (coordinate 3),.mul pivot (coordinate 4)]⟩

def signs (z : Fin 5 → ℝ) : Prop :=
  0 < FiveChamberCosts.crossed (1+z 2) (z 3) (z 4) ∧
  0 < FiveFractionalBudget.spectralDff (1+z 2) (z 3) (z 4)

abbrev Budget (U : Unitary4) (x : Fin 5 → ℝ) : Prop :=
  (∑ i, x i * ordinaryCost (weight U) (FiveSectionData.axes 3 i)) < -expectation (weight U) exceptional

/-- The large chart also carries two strict inequalities on its crossed minors. -/
theorem large_cover (U : Unitary4) (x : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hlarge : 1 ≤ x 2) (hc : Budget U x) :
    ∃ z, (∀ i, 0 ≤ z i) ∧ Represents large x z ∧ signs z := by
  let τ := canonicalObstruction (weight U)
  let m := ordinaryCost (weight U)
  have hm (i : Fin 13) : 0 ≤ m i := ordinaryCost_nonneg U i
  have hC : x 0*m 0+x 1*m 1+x 2*m 2+x 3*m 7+x 4*m 8 < 2*τ := by
    unfold Budget at hc
    rw [Fin.sum_univ_five] at hc
    change x 0*m 0+x 1*m 1+x 2*m 2+x 3*m 7+x 4*m 8 < -expectation (weight U) exceptional at hc
    dsimp only [τ,canonicalObstruction]
    linarith only [hc]
  have ht : 0 < τ := by
    linarith only [hC,mul_nonneg (hx 0) (hm 0),mul_nonneg (hx 1) (hm 1),
      mul_nonneg (hx 2) (hm 2),mul_nonneg (hx 3) (hm 7),mul_nonneg (hx 4) (hm 8)]
  have h20 : τ^2 ≤ m 2*m 0 := unitary_principal_product U 3 1 (by decide) (by decide) (by decide) ht.le
  have h21 : τ^2 ≤ m 2*m 1 := unitary_principal_product U 3 2 (by decide) (by decide) (by decide) ht.le
  have hm2 : 0 < m 2 := by
    rcases (hm 2).eq_or_lt with h | h
    · rw [← h,zero_mul] at h20
      exact False.elim ((not_lt_of_ge h20) (sq_pos_of_pos ht))
    · exact h
  let u := 1-x 2*(x 0+x 1)
  let D := x 3/u
  let E := x 4/u
  obtain ⟨hu,hc'⟩ := SpectralOrbit.compress_principal_budget ht hm2 (hx 2) (hx 0) (hx 1)
    (add_nonneg (mul_nonneg (hx 3) (hm 7)) (mul_nonneg (hx 4) (hm 8))) h20 h21 (by linarith only [hC])
  have hu' : 0 < u := hu
  have hD : 0 ≤ D := div_nonneg (hx 3) hu'.le
  have hE : 0 ≤ E := div_nonneg (hx 4) hu'.le
  have hcost : x 2*m 2+D*m 7+E*m 8 < -expectation (weight U) exceptional := by
    change x 2*m 2+(x 3*m 7+x 4*m 8)/u < 2*τ at hc'
    simp only [D,E,add_div,div_mul_eq_mul_div,τ,canonicalObstruction] at hc' ⊢
    linarith only [hc']
  have hδ : 0 < FiveChamberCosts.crossed (x 2) D E := by
    apply FiveChamberCosts.dff_pos (stabilizerUnitary 4 U) (hx 2) hD hE
    simpa only [exceptional_stabilizer,ordinaryCost_stabilizer,
      show ContactOrbitData.axis 4 0 = 2 by decide +kernel,
      show ContactOrbitData.axis 4 9 = 7 by decide +kernel,
      show ContactOrbitData.axis 4 10 = 8 by decide +kernel] using hcost
  have hψ := SixDisjointCosts.spectral_pos_of_crossed (hx 2) hD hE hδ
  let X := x 2*x 0/u
  let Y := x 2*x 1/u
  let z : Fin 5 → ℝ := ![X,Y,x 2-1,D,E]
  have hX : 0 ≤ X := div_nonneg (mul_nonneg (hx 2) (hx 0)) hu'.le
  have hY : 0 ≤ Y := div_nonneg (mul_nonneg (hx 2) (hx 1)) hu'.le
  have hZ : 1+X+Y = 1/u := by
    dsimp only [X,Y]
    field_simp [hu'.ne']
    dsimp only [u]
    ring
  have hp : pivot.value z = x 2 := by
    change (constant 1 : Expr 5).value z+(coordinate 2 : Expr 5).value z = _
    simp [z,Matrix.cons_val_two]
  have htotal : total.value z = 1/u := by simpa [total,Expr.value,z] using hZ
  have hden : large.denominator.value z = x 2/u := by
    change pivot.value z*total.value z = _
    simp only [hp,htotal,div_eq_mul_inv,one_mul]
  refine ⟨z,?_,⟨?_,?_⟩,?_⟩
  · intro i
    fin_cases i
    · exact hX
    · exact hY
    · exact sub_nonneg.mpr hlarge
    · exact hD
    · exact hE
  · rw [hden]
    exact div_pos (zero_lt_one.trans_le hlarge) hu'
  · intro i
    rw [hden]
    fin_cases i
    · change (coordinate 0 : Expr 5).value z = x 2/u*x 0
      rw [coordinate_value]
      change x 2*x 0/u = _
      ring
    · change (coordinate 1 : Expr 5).value z = x 2/u*x 1
      rw [coordinate_value]
      change x 2*x 1/u = _
      ring
    · change pivot.value z*large.denominator.value z = x 2/u*x 2
      rw [hp,hden,mul_comm]
    · change pivot.value z*(coordinate 3 : Expr 5).value z = x 2/u*x 3
      rw [hp,coordinate_value]
      change x 2*(x 3/u) = _
      ring
    · change pivot.value z*(coordinate 4 : Expr 5).value z = x 2/u*x 4
      rw [hp,coordinate_value]
      change x 2*(x 4/u) = _
      ring
  · change 0 < FiveChamberCosts.crossed (1+(x 2-1)) D E ∧ 0 < FiveFractionalBudget.spectralDff (1+(x 2-1)) D E
    simpa only [show 1+(x 2-1) = x 2 by ring] using And.intro hδ hψ

end OMA.MDO4.ThreePrincipalCrossed
