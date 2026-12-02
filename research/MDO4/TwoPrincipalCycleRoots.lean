import MDO4.HessianRadialFamily
import MDO4.TwoPrincipalCycleCharts

/-! The remaining two-principal solutions form a connected radial root graph. -/

namespace OMA.MDO4.TwoPrincipalCycleRoots

open Matrix Polynomial SpectralCubic Set
open TwoPrincipalCycleCharts
open HessianRadialFamily (gap)
open SectionPolynomial (value)
open BlockGapCoordinates (exceptionalInt ordinaryInt)
open SpectralMatching (basisIndex hessian sum14)
open scoped Polynomial BigOperators

noncomputable section

abbrev Parameters := {z : Fin 5 → ℝ // ∀ i, 0 < z i}

def ref : Parameters := ⟨fun _ => 1, fun _ => zero_lt_one⟩

private theorem parameters_convex : Convex ℝ {z : Fin 5 → ℝ | ∀ i, 0 < z i} := by
  have h : {z : Fin 5 → ℝ | ∀ i, 0 < z i} = Set.pi univ (fun _ => Ioi (0 : ℝ)) := by
    ext z
    simp [Set.mem_pi]
  rw [h]
  exact convex_pi (fun _ _ => convex_Ioi _)

instance : PreconnectedSpace Parameters :=
  isPreconnected_iff_preconnectedSpace.mp (parameters_convex.isPathConnected
    ⟨ref.val, ref.property⟩).isConnected.isPreconnected

theorem continuous_base : Continuous (fun z : Parameters => base z.val) := by
  have h (i : Fin 5) : Continuous (fun z : Parameters => z.val i) := (continuous_apply i).comp continuous_subtype_val
  have ha : Continuous (fun z : Parameters => principal z.val) := by
    unfold principal fixed
    exact ((continuous_const.add (h 3)).add (h 4)).add (h 0)
  have hd (z : Parameters) : principal z.val * (1+z.val 1) ≠ 0 :=
    (mul_pos (principal_pos z.val z.property) (add_pos zero_lt_one (z.property 1))).ne'
  have hb : Continuous (fun z : Parameters => secondPrincipal z.val) :=
    (h 1).div (ha.mul (continuous_const.add (h 1))) hd
  apply continuous_pi
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact h 2
  · exact continuous_const
  · exact h 3
  · exact h 4

theorem shape (u : Parameters) : SignedRadialRoot.Shape
    (CrossedScalePolynomial.polynomial moving terms (base u.val)) 3 := by
  let p := CrossedScalePolynomial.polynomial moving terms (base u.val)
  have hs := radial_signs u.val u.property
  have h₄ : p.coeff 4 < 0 := by
    dsimp only [p]
    rw [CrossedScalePolynomial.coeff_polynomial]
    exact hs.2
  have hdegree : p.natDegree = 4 := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (CrossedScalePolynomial.natDegree_le moving terms _ 4 degree_bound) h₄.ne
  have hlo (j : ℕ) (hj : j < 3) : 0 < p.coeff j := by
    dsimp only [p]
    rw [CrossedScalePolynomial.coeff_polynomial]
    exact hs.1 j hj
  refine ⟨hlo 0 (by decide), by rw [hdegree]; decide, by rw [leadingCoeff,hdegree]; exact h₄,
    (fun j hj => (hlo j hj).le), ?_⟩
  intro j hj
  rcases eq_or_lt_of_le (show 4 ≤ j by omega) with he | he
  · exact he ▸ h₄.le
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rwa [hdegree])]

def root (u : Parameters) : ℝ := SignedRadialRoot.root (shape u)

theorem root_eq_of_value_zero (u : Parameters) (t : ℝ) (ht : 0 < t) (hz : value (scale u.val t) terms = 0) :
    root u = t := by
  apply SignedRadialRoot.root_eq (shape u) (by decide) ht
  rwa [CrossedScalePolynomial.eval_polynomial]

theorem ref_scale (t : ℝ) : scale ref.val t = ![4,1/8,t,t,1,1] := by
  rw [scale_eq]
  have ha : principal ref.val = 4 := by norm_num [ref,principal,fixed]
  have hb : secondPrincipal ref.val = 1/8 := by
    rw [secondPrincipal,ha]
    norm_num [ref]
  rw [ha,hb]
  simp [ref]

private def basisRows : Matrix (Fin 7) (Fin 14) ℤ :=
  ![![2,1,1,1,0,1,0,0,0,0,1,0,0,0],
    ![1,1,0,0,0,1,1,0,0,0,0,0,0,0],
    ![1,0,0,0,0,0,0,0,0,0,0,0,1,0],
    ![0,1,0,1,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,1,0,0,0,0,1,0,0,0],
    ![0,0,0,1,0,0,0,0,1,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,1,0,0,1]]

set_option maxRecDepth 40000 in
private theorem basis_rows : ∀ i : Fin 14,
    exceptionalInt (basisIndex i) = basisRows 0 i ∧
    ∀ j : Fin 6, ordinaryInt (axes j) (basisIndex i) = basisRows j.succ i := by decide +kernel

private theorem gap_formula (a b c d e f : ℝ) :
    gap axes ![a,b,c,d,e,f] = ![2+a+b,1+a+c,1,1+c+e,0,1+a+d,a,0,e,0,1+d+f,0,b,f] := by
  funext i
  obtain ⟨h₀,h⟩ := basis_rows i
  simp only [gap,h₀,h,Fin.sum_univ_succ,Fin.sum_univ_zero,basisRows,
    Matrix.cons_val_zero,Matrix.cons_val_succ,add_zero]
  fin_cases i <;> norm_num only [Matrix.cons_val_zero', Matrix.cons_val_succ',
    Int.cast_zero, Int.cast_one, Int.cast_ofNat, mul_one, mul_zero, zero_add, add_zero] <;> ring

private theorem quadratic_exact (a b c d e f : ℝ) :
    quadratic (gap axes ![a,b,c,d,e,f]) = 2 * ((1+e+f-a)*(c+d)+1+e+f+a*b-b*(e+f)) := by
  rw [gap_formula]
  simp [quadratic, polar, hessian, ones, Matrix.mulVec, dotProduct, sum14]
  ring

theorem quadratic_scale (z : Fin 5 → ℝ) (t : ℝ) :
    quadratic (gap axes (scale z t)) = 2*(cutNum z-cutDen z*t) := by
  rw [scale_eq,quadratic_exact]
  unfold cutNum cutDen principal fixed
  ring

theorem quadratic_neg_at_root (z : Parameters) : quadratic (gap axes (scale z.val (root z))) < 0 := by
  have h : 0 < (CrossedScalePolynomial.polynomial moving terms (base z.val)).eval (cut z.val) := by
    rw [CrossedScalePolynomial.eval_polynomial]
    exact q_at_cut_pos z.val z.property
  have hc : cut z.val < root z := (SignedRadialRoot.eval_pos_iff (shape z) (by decide) (cut_pos z.val z.property)).mp h
  have hneg : cutNum z.val - cutDen z.val * root z < 0 := by
    apply sub_neg.mpr
    have hh := (div_lt_iff₀ (cutDen_pos z.val z.property)).mp hc
    simpa only [mul_comm (root z)] using hh
  rw [quadratic_scale]
  exact mul_neg_of_pos_of_neg (by norm_num) hneg

/-- Every positive candidate above the bounded principal interval is represented by the chart. -/
theorem scaled_form (y : Fin 6 → ℝ) (hy : ∀ i, 0 < y i) (hab : y 0*y 1 < 1)
    (ha : 1+y 4+y 5 < y 0) : ∃ z : Parameters, scale z.val (y 3) = y := by
  let A := y 0-(1+y 4+y 5)
  let B := y 0*y 1/(1-y 0*y 1)
  let z : Parameters := ⟨![A,B,y 2/y 3,y 4,y 5], by
    intro i
    fin_cases i
    · exact sub_pos.mpr ha
    · exact div_pos (mul_pos (hy 0) (hy 1)) (sub_pos.mpr hab)
    · exact div_pos (hy 2) (hy 3)
    · exact hy 4
    · exact hy 5⟩
  have ha' : principal z.val = y 0 := by
    change 1+y 4+y 5+(y 0-(1+y 4+y 5)) = y 0
    ring
  have hB : y 0*y 1*(1+B) = B := by
    dsimp only [B]
    field_simp [(sub_pos.mpr hab).ne']
    ring
  have hb' : secondPrincipal z.val = y 1 := by
    rw [secondPrincipal,ha']
    change B / (y 0*(1+B)) = y 1
    have hden := (mul_pos (hy 0) (add_pos zero_lt_one (show 0 < B from z.property 1))).ne'
    apply (div_eq_iff hden).mpr
    calc
      B = y 0*y 1*(1+B) := hB.symm
      _ = _ := by ring
  refine ⟨z, ?_⟩
  rw [scale_eq,ha',hb']
  funext i
  fin_cases i
  · rfl
  · rfl
  · change y 3*(y 2/y 3) = y 2
    rw [mul_comm,div_mul_cancel₀ _ (hy 3).ne']
  · rfl
  · rfl
  · rfl

end

end OMA.MDO4.TwoPrincipalCycleRoots
