import MDO4.PrincipalTriangleCertificate
import MDO4.PrincipalTriangleDomain

/-! The exact charts bound the radial sections and the region of nonpositive quadratic height. -/

namespace OMA.MDO4.PrincipalTriangleCharts

open Matrix
open PrincipalTriangleDomain (Feasible)
open PrincipalTriangleCertificate
open SectionPolynomial (Term value)
open LaurentSection (Chart Represents scalarProduct)
open SectionExpression (Expr)
open FiveChamberCertificate (constant coordinate constant_value coordinate_value)
open scoped BigOperators

noncomputable section

set_option maxRecDepth 8000
set_option maxHeartbeats 10000000

private theorem anchor_le {m : ℕ} (c : Chart 6 6 m) (D : Fin m → ℕ) (p : List (Term 6))
    (k : ℤ) (w : ℕ) (h : check c D p k w = true)
    (x z : Fin 6 → ℝ) (hz : ∀ i, 0 ≤ z i) (hr : Represents c x z) : (k : ℝ) ≤ scalarProduct c z D * value x p := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have hs := SectionExpression.nonneg_of_checkNonnegative w _ h.2 z hz
  simp only [Expr.value, constant_value, LaurentSection.cleared_value c D p x z hr h.1] at hs
  linarith only [hs]

private def joint (u : Fin 3 → ℝ) (x : Fin 6 → ℝ) : Fin 6 → ℝ := Fin.append u (x ∘ crossedIndex)

private theorem joint_prefix (u : Fin 3 → ℝ) (x : Fin 6 → ℝ) : joint u x ∘ principalIndex = u := by
  funext i
  simp [joint, Function.comp_apply, principalIndex]

private theorem joint_nonneg (u : Fin 3 → ℝ) (x : Fin 6 → ℝ) (hu : ∀ i, 0 ≤ u i) (hx : ∀ i, 0 ≤ x i) :
    ∀ j, 0 ≤ joint u x j := by
  intro j
  refine Fin.addCases (m := 3) (n := 3) (fun i => ?_) (fun i => ?_) j
  · simpa [joint] using hu i
  · change 0 ≤ Fin.append u (x ∘ crossedIndex) (Fin.natAdd 3 i)
    rw [Fin.append_right]
    exact hx (crossedIndex i)

private theorem projected_rep (c : Fin 7) (x : Fin 6 → ℝ) (u : Fin 3 → ℝ)
    (hr : ProjectiveSection.Represents (PrincipalCharts.three c) (x ∘ principalIndex) u) :
    Represents (projected c) x (joint u x) := by
  have hp := hr.1
  have h (i : Fin 3) : x (principalIndex i) * (PrincipalCharts.three c).denominator.value u =
      ((PrincipalCharts.three c).numerator i).value u := by
    rw [mul_comm]
    exact (hr.2 i).symm
  constructor
  · intro i
    fin_cases i <;> norm_num [projected, scalarProduct, Fin.prod_univ_succ, Matrix.cons_val_succ',
      Matrix.cons_val_zero', lift_value, joint_prefix] <;> exact hp
  · intro i
    fin_cases i <;> norm_num [projected, scalarProduct, Fin.prod_univ_succ, Matrix.cons_val_succ',
      Matrix.cons_val_zero', lift_value, joint_prefix] <;> first | exact h 0 | exact h 1 | exact h 2 | rfl

private theorem projected_scale_pos (c : Fin 7) (j : Fin 5) (x : Fin 6 → ℝ) (u : Fin 3 → ℝ)
    (hr : ProjectiveSection.Represents (PrincipalCharts.three c) (x ∘ principalIndex) u) :
    0 < scalarProduct (projected c) (joint u x) (width j) := by
  have hp := hr.1
  norm_num [projected,width,scalarProduct,Fin.prod_univ_succ,Matrix.cons_val_succ',
    Matrix.cons_val_zero', lift_value, joint_prefix]
  split <;> exact pow_pos hp _

/-- Every projected budget gives a positive radial constant and nonnegative lower coefficients. -/
theorem lower (x : Fin 6 → ℝ) (hx : ∀ i, 0 ≤ x i) (hf : Feasible (x ∘ principalIndex)) :
    0 < value x (part 0) ∧ ∀ j < 5, 0 ≤ value x (part j) := by
  obtain ⟨c,u,hu,hr⟩ := hf.covers (fun i => hx (principalIndex i))
  have h (j : Fin 5) := anchor_le (projected c) (width j) (part j.val) (if j=0 then 1 else 0) 30
    (lower_checked c j) x (joint u x) (joint_nonneg u x hu hx) (projected_rep c x u hr)
  have h₀ : (1 : ℝ) ≤ scalarProduct (projected c) (joint u x) (width 0) * value x (part 0) := by
    simpa using h 0
  refine ⟨pos_of_mul_pos_right (zero_lt_one.trans_le h₀) (projected_scale_pos c 0 x u hr).le,?_⟩
  intro j hj
  let k : Fin 5 := ⟨j,hj⟩
  have hn : 0 ≤ ((if k = 0 then 1 else 0 : ℤ) : ℝ) := by split <;> norm_num
  exact nonneg_of_mul_nonneg_right (hn.trans (h k)) (projected_scale_pos c k x u hr)

theorem leading (x : Fin 6 → ℝ) : value x (part 5) =
    x 3*x 4*x 5*(x 3*x 4+x 3*x 5+x 4*x 5)*
      ((x 0)^2+(x 1)^2+(x 2)^2-2*(x 0*x 1+x 0*x 2+x 1*x 2)) := by
  rw [show value x (part 5) = leadingExpr.value x from SectionExpression.value_eq_of_check 2 _ _ leading_checked x]
  simp [leadingExpr, PrincipalTriangleCertificate.square, PrincipalTriangleCertificate.prod, Expr.value]
  ring

theorem rotation (x : Fin 6 → ℝ) : value (x ∘ rotate) terms = value x terms := by
  rw [← SectionEmbedding.value_lift rotate rotate_injective]
  exact SectionExpression.value_eq_of_check 3 _ _ rotate_checked x

private theorem two_ratios (s x y : ℝ) (h : x+y < s) :
    1+x/(s-(x+y))+y/(s-(x+y)) = s/(s-(x+y)) := by
  field_simp [(sub_pos.mpr h).ne']
  ring

private theorem high_formula (a b c d e f : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hf : 0 ≤ f) (ha : 1 < a) (hP : a*(b+c) < 1) (hF : d+f < a-1) :
    0 < value ![a,b,c,d,e,f] terms := by
  let A := a-1
  let B := a*b/(1-(a*b+a*c))
  let C := a*c/(1-(a*b+a*c))
  let D := d/(A-(d+f))
  let F := f/(A-(d+f))
  let z : Fin 6 → ℝ := ![A,B,C,D,e,F]
  have ha' : 0 < a := zero_lt_one.trans ha
  have hp : a*b+a*c < 1 := by rwa [← mul_add]
  have hA : 0 < A := sub_pos.mpr ha
  have hB : 0 ≤ B := div_nonneg (mul_nonneg ha'.le hb) (sub_pos.mpr hp).le
  have hC : 0 ≤ C := div_nonneg (mul_nonneg ha'.le hc) (sub_pos.mpr hp).le
  have hD : 0 ≤ D := div_nonneg hd (sub_pos.mpr hF).le
  have hF' : 0 ≤ F := div_nonneg hf (sub_pos.mpr hF).le
  have hz : ∀ i, 0 ≤ z i := by
    intro i
    fin_cases i
    · exact hA.le
    · exact hB
    · exact hC
    · exact hD
    · exact he
    · exact hF'
  have haEq : 1+A = a := by dsimp [A]; ring
  have hdenP : 1+B+C = 1/(1-(a*b+a*c)) := two_ratios _ _ _ hp
  have hdenF : 1+D+F = A/(A-(d+f)) := two_ratios _ _ _ hF
  have hbEq : b*((1+A)*(1+B+C)) = B := by rw [haEq,hdenP]; unfold B; ring
  have hcEq : c*((1+A)*(1+B+C)) = C := by rw [haEq,hdenP]; unfold C; ring
  have hdEq : d*(1+D+F) = A*D := by rw [hdenF]; unfold D; ring
  have hfEq : f*(1+D+F) = A*F := by rw [hdenF]; unfold F; ring
  have hr : Represents heightChart ![a,b,c,d,e,f] z := by
    constructor
    · intro i
      fin_cases i <;> norm_num [heightChart,scalarProduct,Fin.prod_univ_succ,z,largePrincipal,
        smallPrincipals,crossedDenominator,Expr.value,Matrix.cons_val_succ',Matrix.cons_val_zero'] <;> positivity
    · intro i
      fin_cases i <;> norm_num [heightChart,scalarProduct,Fin.prod_univ_succ,z,largePrincipal,
        smallPrincipals,crossedDenominator,Expr.value,Matrix.cons_val_succ',Matrix.cons_val_zero'] <;>
        first | exact haEq.symm | exact hbEq | exact hcEq | exact hdEq | exact hfEq | rfl
  have hnonneg : 0 ≤ scalarProduct heightChart z heightWidth := by
    norm_num [heightChart,heightWidth,scalarProduct,Fin.prod_univ_succ,z,largePrincipal,smallPrincipals,
      crossedDenominator,Expr.value,Matrix.cons_val_succ',Matrix.cons_val_zero']
    positivity
  have hh := anchor_le heightChart heightWidth terms 1 23 height_checked _ z hz hr
  have hh₁ : (1 : ℝ) ≤ scalarProduct heightChart z heightWidth * value ![a,b,c,d,e,f] terms := by
    simpa only [Int.cast_one] using hh
  exact pos_of_mul_pos_right (zero_lt_one.trans_le hh₁) hnonneg

/-- If a principal coefficient exceeds one and the adjacent sum is too small, the section factor is positive. -/
theorem high_pos (x : Fin 6 → ℝ) (hx : ∀ i, 0 ≤ x i) (ha : 1 < x 0)
    (hP : x 0*(x 1+x 2) < 1) (hF : x 3+x 5 < x 0-1) : 0 < value x terms := by
  have he : (![x 0,x 1,x 2,x 3,x 4,x 5] : Fin 6 → ℝ) = x := by
    funext i
    fin_cases i <;> rfl
  rw [← he]
  exact high_formula _ _ _ _ _ _ (hx 1) (hx 2) (hx 3) (hx 4) (hx 5) ha hP hF

end

end OMA.MDO4.PrincipalTriangleCharts
