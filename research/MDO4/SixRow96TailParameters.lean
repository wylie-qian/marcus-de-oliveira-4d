import MDO4.SixRow96Seed
import MDO4.PrincipalTriangleDomain

/-! A continuous tail threshold on the nondegenerate singleton triangle cone. -/
namespace OMA.MDO4.SixRow96Tail

open scoped BigOperators Matrix Polynomial Topology
open Set Matrix Polynomial QuadraticForm
open SixRow96Radial (axes terms moving radial chi crossedMass coeff_five coeff_zero natDegree_le)
open SixRow96Spectrum (along continuous_along along_symm det_ne_zero)
open SixRow96Seed (reference)

set_option maxHeartbeats 4500000
set_option maxRecDepth 9000
set_option Elab.async false

private abbrev Vec := Fin 6 → ℝ

def domain : Set Vec := {z | (∀ i, 0 < z i) ∧ z 0<z 1+z 2 ∧ z 1<z 0+z 2 ∧ z 2<z 0+z 1}

theorem convex_domain : Convex ℝ domain := by
  apply convex_iff_forall_pos.mpr
  intro u hu v hv a b ha hb _
  have h₀ (i : Fin 6) : 0 < a*u i+b*v i := add_pos (mul_pos ha (hu.1 i)) (mul_pos hb (hv.1 i))
  refine ⟨h₀,?_,?_,?_⟩
  · change a*u 0+b*v 0 < a*u 1+b*v 1+(a*u 2+b*v 2)
    linarith only [mul_lt_mul_of_pos_left hu.2.1 ha,mul_lt_mul_of_pos_left hv.2.1 hb]
  · change a*u 1+b*v 1 < a*u 0+b*v 0+(a*u 2+b*v 2)
    linarith only [mul_lt_mul_of_pos_left hu.2.2.1 ha,mul_lt_mul_of_pos_left hv.2.2.1 hb]
  · change a*u 2+b*v 2 < a*u 0+b*v 0+(a*u 1+b*v 1)
    linarith only [mul_lt_mul_of_pos_left hu.2.2.2 ha,mul_lt_mul_of_pos_left hv.2.2.2 hb]

abbrev Parameters := {z : Vec // z ∈ domain}

def input (z : Parameters) (i : Fin 6) : ℝ := if i.val < 3 then (z.val i)^2 else z.val i

private theorem square_triangle (z : Vec) (hz : ∀ i, 0 < z i) :
    PrincipalTriangleDomain.Triangle (z ∘ Fin.castAdd 3) ↔
      z 0<z 1+z 2 ∧ z 1<z 0+z 2 ∧ z 2<z 0+z 1 := by
  let u : Fin 3 → ℝ := z ∘ Fin.castAdd 3
  have h₀ : (∑ j ∈ Finset.univ.erase (0:Fin 3), u j) = z 1+z 2 := by
    have h := PrincipalTriangleDomain.sum_complement u 0
    change (∑ j ∈ Finset.univ.erase (0:Fin 3), u j)+z 0 = z 0+z 1+z 2 at h
    linarith only [h]
  have h₁ : (∑ j ∈ Finset.univ.erase (1:Fin 3), u j) = z 0+z 2 := by
    have h := PrincipalTriangleDomain.sum_complement u 1
    change (∑ j ∈ Finset.univ.erase (1:Fin 3), u j)+z 1 = z 0+z 1+z 2 at h
    linarith only [h]
  have h₂ : (∑ j ∈ Finset.univ.erase (2:Fin 3), u j) = z 0+z 1 := by
    have h := PrincipalTriangleDomain.sum_complement u 2
    change (∑ j ∈ Finset.univ.erase (2:Fin 3), u j)+z 2 = z 0+z 1+z 2 at h
    linarith only [h]
  constructor
  · intro h
    exact ⟨(h 0).2.trans_eq h₀,(h 1).2.trans_eq h₁,(h 2).2.trans_eq h₂⟩
  · rintro ⟨h0,h1,h2⟩ i
    refine ⟨hz _,?_⟩
    fin_cases i <;> first | exact h₀.symm ▸ h0 | exact h₁.symm ▸ h1 | exact h₂.symm ▸ h2

private theorem triangle_chi (z : Vec) (hz : ∀ i, 0 < z i) :
    z ∈ domain ↔ chi (fun i => if i.val < 3 then (z i)^2 else z i) < 0 := by
  have h₀ := square_triangle z hz
  have h₁ := PrincipalTriangleDomain.triangle_iff (z ∘ Fin.castAdd 3) (fun i => hz _)
  constructor
  · intro h
    have hD := h₁.mp (h₀.mpr h.2)
    simp only [chi,PrincipalTriangleDomain.discriminant,Function.comp_apply] at *
    change (z 0)^4+(z 1)^4+(z 2)^4-2*((z 0)^2*(z 1)^2+(z 0)^2*(z 2)^2+(z 1)^2*(z 2)^2) < 0 at hD
    change ((z 0)^2)^2+((z 1)^2)^2+((z 2)^2)^2-
      2*((z 0)^2*(z 1)^2+(z 0)^2*(z 2)^2+(z 1)^2*(z 2)^2) < 0
    simpa only [← pow_mul] using hD
  · intro h
    refine ⟨hz,h₀.mp (h₁.mpr ?_)⟩
    change (z 0)^4+(z 1)^4+(z 2)^4-2*((z 0)^2*(z 1)^2+(z 0)^2*(z 2)^2+(z 1)^2*(z 2)^2) < 0
    change ((z 0)^2)^2+((z 1)^2)^2+((z 2)^2)^2-
      2*((z 0)^2*(z 1)^2+(z 0)^2*(z 2)^2+(z 1)^2*(z 2)^2) < 0 at h
    simpa only [← pow_mul] using h

theorem input_pos (z : Parameters) : ∀ i, 0 < input z i := by
  intro i
  unfold input
  split <;> first | exact sq_pos_of_pos (z.property.1 i) | exact z.property.1 i

theorem input_chi (z : Parameters) : chi (input z) < 0 := (triangle_chi z.val z.property.1).mp z.property

theorem exists_input (x : Vec) (hx : ∀ i, 0 < x i) (hchi : chi x < 0) : ∃ z : Parameters, input z = x := by
  let v (i : Fin 6) := if i.val < 3 then Real.sqrt (x i) else x i
  have hv (i : Fin 6) : 0 < v i := by unfold v; split <;> first | exact Real.sqrt_pos.mpr (hx i) | exact hx i
  have he : (fun i : Fin 6 => if i.val < 3 then (v i)^2 else v i) = x := by
    funext i
    by_cases hi : i.val < 3 <;> simp [v,hi,Real.sq_sqrt (hx i).le]
  exact ⟨⟨v,(triangle_chi v hv).mpr (by rw [he]; exact hchi)⟩,he⟩

theorem continuous_input : Continuous input := by
  apply continuous_pi
  intro i
  have hi : Continuous (fun z : Parameters => z.val i) := (continuous_apply i).comp continuous_subtype_val
  unfold input
  split
  · exact hi.pow 2
  · exact hi

private theorem coeff_negative (x : Vec) (hx : ∀ i, 0 < x i) (hchi : chi x < 0) : (radial x).coeff 5 < 0 := by
  rw [coeff_five]
  have h3 := hx 3
  have h4 := hx 4
  have h5 := hx 5
  exact mul_neg_of_pos_of_neg (by unfold crossedMass; positivity) hchi

private noncomputable def mass (x : Vec) : ℝ := ∑ j : Fin 5, |(radial x).coeff j.val|

noncomputable def far (x : Vec) : ℝ := 14+mass x/(-(radial x).coeff 5)

private theorem mass_nonneg (x : Vec) : 0 ≤ mass x := Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem far_lower (x : Vec) (hx : ∀ i, 0 < x i) (hchi : chi x < 0) : 14 ≤ far x :=
  le_add_of_nonneg_right (div_nonneg (mass_nonneg x) (neg_pos.mpr (coeff_negative x hx hchi)).le)

theorem continuous_far : Continuous (fun z : Parameters => far (input z)) := by
  have hc (j : ℕ) : Continuous (fun z : Parameters => (radial (input z)).coeff j) :=
    CrossedScalePolynomial.continuous_coeff moving terms input continuous_input j
  exact continuous_const.add ((continuous_finsetSum _ fun (j : Fin 5) _ => (hc j.val).abs).div
    ((hc 5).neg) fun z => neg_ne_zero.mpr (coeff_negative _ (input_pos z) (input_chi z)).ne)

private theorem eval_lower_sum (p : ℝ[X]) (hp : p.natDegree ≤ 5) (t : ℝ) :
    p.eval t = (∑ j : Fin 5, p.coeff j.val*t^j.val)+p.coeff 5*t^5 := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp),Finset.sum_range_succ]
  rw [Fin.sum_univ_eq_sum_range (fun j => p.coeff j*t^j)]

theorem far_negative (x : Vec) (hx : ∀ i, 0 < x i) (hchi : chi x < 0) :
    (radial x).eval (far x) < 0 := by
  let t := far x
  let a := -(radial x).coeff 5
  have ha : 0 < a := neg_pos.mpr (coeff_negative x hx hchi)
  have ht : (1:ℝ) ≤ t := (by norm_num : (1:ℝ)≤14).trans (far_lower x hx hchi)
  have hterm (i : Fin 5) : (radial x).coeff i.val*t^i.val ≤ |(radial x).coeff i.val| * t^4 := by
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (zero_le_one.trans ht) _)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega : i.val ≤ 4)) (abs_nonneg _))
  have hsum : (∑ i : Fin 5, (radial x).coeff i.val*t^i.val) ≤ mass x*t^4 := by
    rw [mass,Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => hterm i
  have hf : mass x < a*t := by
    change mass x < a*(14+mass x/a)
    rw [mul_add,← mul_div_assoc,mul_div_cancel_left₀ _ ha.ne']
    exact lt_add_of_pos_left _ (mul_pos ha (by norm_num : (0:ℝ)<14))
  have ht₄ : 0 < t^4 := pow_pos (zero_lt_one.trans_le ht) _
  change (radial x).eval t < 0
  calc
    _ = (∑ j : Fin 5, (radial x).coeff j.val*t^j.val)+(radial x).coeff 5*t^5 := eval_lower_sum _ (natDegree_le x) t
    _ ≤ mass x*t^4+(radial x).coeff 5*t^5 := add_le_add_left hsum _
    _ < (a*t)*t^4+(radial x).coeff 5*t^5 := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_right hf ht₄) le_rfl
    _ = 0 := by dsimp only [a]; ring

noncomputable def ref : Parameters := ⟨![Real.sqrt (1/2),Real.sqrt (1/2),Real.sqrt (1/2),1,1,1],by
  have hd : 0 < Real.sqrt (1/2) := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨fun i => ?_,?_,?_,?_⟩
  · fin_cases i <;> first | exact hd | exact zero_lt_one
  all_goals change Real.sqrt (1/2) < Real.sqrt (1/2)+Real.sqrt (1/2); linarith only [hd]⟩

theorem ref_input : input ref = (reference (R := ℝ)) := by
  funext i
  fin_cases i <;> first | exact Real.sq_sqrt (by norm_num : (0:ℝ)≤1/2) | rfl

end OMA.MDO4.SixRow96Tail
