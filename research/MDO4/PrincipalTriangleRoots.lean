import MDO4.HessianRadialFamily
import MDO4.PrincipalTriangleCharts

/-! The projected three-principal triangle has a connected simple matching-root graph. -/

namespace OMA.MDO4.PrincipalTriangleRoots

open Set Matrix Polynomial SpectralCubic PrincipalTriangleDomain PrincipalTriangleCertificate
open HessianRadialFamily (gap)
open BlockGapCoordinates (exceptionalInt ordinaryInt)
open SpectralMatching (basisIndex hessian sum14)
open SectionPolynomial (value)
open scoped BigOperators Polynomial

noncomputable section

abbrev Principal := (domain : Set Triple)
abbrev Crossed := {v : Triple // ∀ i, 0 < v i}
abbrev Parameters := Principal × Crossed

instance : PreconnectedSpace Principal :=
  isPreconnected_iff_preconnectedSpace.mp pathConnected.isConnected.isPreconnected

private theorem crossed_convex : Convex ℝ {v : Triple | ∀ i, 0 < v i} := by
  have he : {v : Triple | ∀ i, 0 < v i} = Set.pi univ (fun _ => Ioi (0 : ℝ)) := by
    ext v
    simp [Set.mem_pi]
  rw [he]
  exact convex_pi (fun _ _ => convex_Ioi _)

instance : PreconnectedSpace Crossed :=
  isPreconnected_iff_preconnectedSpace.mp (crossed_convex.isPathConnected
    ⟨fun _ => 1, fun _ => zero_lt_one⟩).isConnected.isPreconnected

def input (z : Parameters) : Fin 6 → ℝ := Fin.append (fun i => (z.1.val i)^2) z.2.val

theorem input_prefix (z : Parameters) : input z ∘ principalIndex = fun i => (z.1.val i)^2 := by
  funext i
  simp [input,Function.comp_apply,principalIndex]

theorem input_pos (z : Parameters) : ∀ i, 0 < input z i := by
  intro i
  refine Fin.addCases (m := 3) (n := 3) (fun j => ?_) (fun j => ?_) i
  · simpa [input] using sq_pos_of_pos ((z.1.property.1 j).1)
  · change 0 < Fin.append (fun i => (z.1.val i)^2) z.2.val (Fin.natAdd 3 j)
    rw [Fin.append_right]
    exact z.2.property j

theorem continuous_input : Continuous input := by
  apply continuous_pi
  intro i
  refine Fin.addCases (m := 3) (n := 3) (fun j => ?_) (fun j => ?_) i
  · simp only [input,Fin.append_left]
    exact (((continuous_apply j).comp continuous_subtype_val).comp continuous_fst).pow 2
  · simp only [input,Fin.append_right]
    exact ((continuous_apply j).comp continuous_subtype_val).comp continuous_snd

private def radial (x : Fin 6 → ℝ) : ℝ[X] := CrossedScalePolynomial.polynomial moving terms x

private theorem radial_lows (x : Fin 6 → ℝ) (hx : ∀ i, 0 < x i) (hf : Feasible (x ∘ principalIndex)) :
    (0 < (radial x).coeff 0) ∧ (∀ j < 5, 0 ≤ (radial x).coeff j) := by
  simp_rw [radial,CrossedScalePolynomial.coeff_polynomial]
  exact PrincipalTriangleCharts.lower x (fun i => (hx i).le) hf

theorem shape (z : Parameters) : SignedRadialRoot.Shape (CrossedScalePolynomial.polynomial moving terms (input z)) 5 := by
  have hx := input_pos z
  have hf : Feasible (input z ∘ principalIndex) := by rw [input_prefix]; exact z.1.property.2
  obtain ⟨h₀,hL⟩ := radial_lows (input z) hx hf
  have h₅ : (radial (input z)).coeff 5 < 0 := by
    rw [radial,CrossedScalePolynomial.coeff_polynomial,PrincipalTriangleCharts.leading]
    have h := (triangle_iff z.1.val (fun i => (z.1.property.1 i).1)).mp z.1.property.1
    have he : (input z 0)^2+(input z 1)^2+(input z 2)^2-
        2*(input z 0*input z 1+input z 0*input z 2+input z 1*input z 2) =
        discriminant (z.1.val 0) (z.1.val 1) (z.1.val 2) := by
      change ((z.1.val 0)^2)^2+((z.1.val 1)^2)^2+((z.1.val 2)^2)^2 -
        2*((z.1.val 0)^2*(z.1.val 1)^2+(z.1.val 0)^2*(z.1.val 2)^2+(z.1.val 1)^2*(z.1.val 2)^2) = _
      unfold discriminant
      ring
    rw [he]
    have hCross : 0 < input z 3*input z 4*input z 5*(input z 3*input z 4+input z 3*input z 5+input z 4*input z 5) :=
      mul_pos (mul_pos (mul_pos (hx 3) (hx 4)) (hx 5))
        (add_pos (add_pos (mul_pos (hx 3) (hx 4)) (mul_pos (hx 3) (hx 5))) (mul_pos (hx 4) (hx 5)))
    exact mul_neg_of_pos_of_neg hCross h
  have hd : (radial (input z)).natDegree = 5 := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (CrossedScalePolynomial.natDegree_le moving terms _ 5 degree_bound) h₅.ne
  change SignedRadialRoot.Shape (radial (input z)) 5
  refine ⟨h₀,by rw [hd]; decide,by rw [leadingCoeff,hd]; exact h₅,hL,?_⟩
  intro j hj
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rwa [hd])]

def root (z : Parameters) : ℝ := SignedRadialRoot.root (shape z)

def scaleAt (z : Parameters) (t : ℝ) : Fin 6 → ℝ := CrossedScalePolynomial.scale moving (input z) t

theorem root_eq_of_value_zero (z : Parameters) (t : ℝ) (ht : 0 < t) (h : value (scaleAt z t) terms = 0) : root z = t := by
  apply SignedRadialRoot.root_eq (shape z) (by decide) ht
  rwa [CrossedScalePolynomial.eval_polynomial]

theorem root_value_zero (z : Parameters) : value (scaleAt z (root z)) terms = 0 := by
  rw [scaleAt, ← CrossedScalePolynomial.eval_polynomial]
  exact SignedRadialRoot.eval_root (shape z)

private theorem leading_negative_of_zero (x : Fin 6 → ℝ) (hx : ∀ i, 0 < x i) (hf : Feasible (x ∘ principalIndex))
    (hzero : value x terms = 0) : value x (part 5) < 0 := by
  let p := radial x
  have hd : p.natDegree < 6 := (CrossedScalePolynomial.natDegree_le moving terms x 5 degree_bound).trans_lt (by decide)
  have he : p.eval 1 = value x terms := by
    dsimp only [p,radial]
    rw [CrossedScalePolynomial.eval_polynomial,CrossedScalePolynomial.scale_one]
  by_contra! hn
  have h : 0 ≤ p.coeff 5 := by
    dsimp only [p,radial]
    rwa [CrossedScalePolynomial.coeff_polynomial]
  have hLow := radial_lows x hx hf
  have hnn (i : ℕ) (hi : i ∈ Finset.range 6) : 0 ≤ p.coeff i := by
    have hi' := Finset.mem_range.mp hi
    rcases lt_or_ge i 5 with hi | hi
    · exact hLow.2 i hi
    · have : i = 5 := by omega
      simpa only [this] using h
  have hEval := Polynomial.eval_eq_sum_range' hd (1 : ℝ)
  simp only [one_pow,mul_one,he,hzero] at hEval
  have hle := Finset.single_le_sum (f := fun i => p.coeff i) hnn (by decide : 0 ∈ Finset.range 6)
  rw [← hEval] at hle
  exact hLow.1.not_ge hle

/-- A genuine positive section root supplies a positive triangle and comes from scale one. -/
theorem parameter_of_root (x : Fin 6 → ℝ) (hx : ∀ i, 0 < x i) (hf : Feasible (x ∘ principalIndex))
    (hz : value x terms = 0) : ∃ z : Parameters, input z = x ∧ root z = 1 := by
  let u : Triple := fun i => Real.sqrt (x (principalIndex i))
  have hu (i : Fin 3) : 0 < u i := Real.sqrt_pos.2 (hx (principalIndex i))
  have hu2 (i : Fin 3) : (u i)^2 = x (principalIndex i) := Real.sq_sqrt (hx (principalIndex i)).le
  have hn := leading_negative_of_zero x hx hf hz
  rw [PrincipalTriangleCharts.leading] at hn
  have hCross : 0 ≤ x 3*x 4*x 5*(x 3*x 4+x 3*x 5+x 4*x 5) :=
    mul_nonneg (mul_nonneg (mul_nonneg (hx 3).le (hx 4).le) (hx 5).le)
      (add_nonneg (add_nonneg (mul_nonneg (hx 3).le (hx 4).le) (mul_nonneg (hx 3).le (hx 5).le))
        (mul_nonneg (hx 4).le (hx 5).le))
  have hdisc := neg_of_mul_neg_right hn hCross
  have he : discriminant (u 0) (u 1) (u 2) =
      (x 0)^2+(x 1)^2+(x 2)^2-2*(x 0*x 1+x 0*x 2+x 1*x 2) := by
    unfold discriminant
    rw [show (u 0)^4 = ((u 0)^2)^2 by ring,show (u 1)^4 = ((u 1)^2)^2 by ring,
      show (u 2)^4 = ((u 2)^2)^2 by ring,hu2 0,hu2 1,hu2 2]
    rfl
  have htri : Triangle u := by
    apply (triangle_iff u hu).mpr
    rwa [he]
  have hFeasible : Feasible (fun i => (u i)^2) := by
    have h : (fun i => (u i)^2) = x ∘ principalIndex := funext hu2
    rwa [h]
  let z : Parameters := (⟨u,htri,hFeasible⟩,⟨x ∘ crossedIndex,fun i => hx (crossedIndex i)⟩)
  have hin : input z = x := by
    funext i
    refine Fin.addCases (m := 3) (n := 3) (fun j => ?_) (fun j => ?_) i
    · simpa [input,z,principalIndex] using hu2 j
    · change Fin.append (fun i => (u i)^2) (x ∘ crossedIndex) (Fin.natAdd 3 j) = x (Fin.natAdd 3 j)
      exact Fin.append_right _ _ _
  refine ⟨z,hin,root_eq_of_value_zero z 1 zero_lt_one ?_⟩
  simpa only [scaleAt,CrossedScalePolynomial.scale_one,hin] using hz

def k (x : Fin 6 → ℝ) : ℝ :=
  1+x 0*x 1+x 0*x 2+x 1*x 2+(1-x 2)*x 3+(1-x 0)*x 4+(1-x 1)*x 5+
    x 3*x 4+x 3*x 5+x 4*x 5

private def basisRows : Matrix (Fin 7) (Fin 14) ℤ :=
  ![![2,1,1,1,0,1,0,0,0,0,1,0,0,0],
    ![1,1,0,0,0,1,1,0,0,0,0,0,0,0],
    ![1,0,0,0,0,0,0,0,0,0,0,0,1,0],
    ![1,0,1,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,1,1,0,0,0,0,0,0,1,1,0,0],
    ![0,1,0,1,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,1,0,0,1]]

set_option maxRecDepth 40000 in
private theorem basis_rows : ∀ i : Fin 14, exceptionalInt (basisIndex i) = basisRows 0 i ∧
    ∀ j : Fin 6, ordinaryInt (axes j) (basisIndex i) = basisRows j.succ i := by decide +kernel

private theorem gap_formula (a b c d e f : ℝ) : gap axes ![a,b,c,d,e,f] =
    ![2+a+b+c,1+a+e,1+c+d,1+d+e,0,1+a,a,0,0,0,1+d+f,d,b,f] := by
  funext i
  obtain ⟨h₀,h⟩ := basis_rows i
  simp only [gap,h₀,h,Fin.sum_univ_succ,Fin.sum_univ_zero,basisRows,
    Matrix.cons_val_zero,Matrix.cons_val_succ,add_zero]
  fin_cases i <;> norm_num only [Matrix.cons_val_zero',Matrix.cons_val_succ',Int.cast_zero,Int.cast_one,
    Int.cast_ofNat,mul_one,mul_zero,zero_add,add_zero] <;> ring

theorem quadratic_formula (x : Fin 6 → ℝ) : quadratic (gap axes x) = 2*k x := by
  have hx : ![x 0,x 1,x 2,x 3,x 4,x 5] = x := by
    funext i
    fin_cases i <;> rfl
  rw [show gap axes x = gap axes ![x 0,x 1,x 2,x 3,x 4,x 5] from congrArg (gap axes) hx.symm, gap_formula]
  simp [k,quadratic,polar,hessian,ones,Matrix.mulVec,dotProduct,sum14]
  ring

private theorem k_rotate (x : Fin 6 → ℝ) : k (x ∘ rotate) = k x := by
  unfold k
  change 1+x 1*x 2+x 1*x 0+x 2*x 0+(1-x 0)*x 4+(1-x 1)*x 5+(1-x 2)*x 3+
    x 4*x 5+x 4*x 3+x 5*x 3 = _
  ring

private theorem k_small (x : Fin 6 → ℝ) (hx : ∀ i, 0 ≤ x i) (ha : x 0 ≤ 1) (hb : x 1 ≤ 1) (hc : x 2 ≤ 1) :
    0 < k x := by
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  have h3 := hx 3
  have h4 := hx 4
  have h5 := hx 5
  have ha' := sub_nonneg.mpr ha
  have hb' := sub_nonneg.mpr hb
  have hc' := sub_nonneg.mpr hc
  unfold k
  positivity

private theorem k_large (x : Fin 6 → ℝ) (hx : ∀ i, 0 ≤ x i) (hBig : 1 < x 0)
    (hStar : x 0*(x 1+x 2) < 1) (hq : value x terms = 0) : 0 < k x := by
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  have h3 := hx 3
  have h4 := hx 4
  have h5 := hx 5
  have hSmall : x 1+x 2 < 1 := (le_mul_of_one_le_left (add_nonneg (hx 1) (hx 2)) hBig.le).trans_lt hStar
  have hb : 0 ≤ 1-x 1 := by linarith only [hSmall,hx 2]
  have hc : 0 ≤ 1-x 2 := by linarith only [hSmall,hx 1]
  have hF : x 0-1 ≤ x 3+x 5 := by
    by_contra! hn
    exact (PrincipalTriangleCharts.high_pos x hx hBig hStar hn).ne' hq
  have he : 0 ≤ 1-x 0+x 3+x 5 := by linarith only [hF]
  calc
    0 < 1+x 0*x 1+x 0*x 2+x 1*x 2+(1-x 2)*x 3+(1-x 1)*x 5+x 3*x 5+
        x 4*(1-x 0+x 3+x 5) := by positivity
    _ = k x := by unfold k; ring

/-- Every nonnegative section root in the principal projection has positive quadratic height. -/
theorem quadratic_pos (x : Fin 6 → ℝ) (hx : ∀ i, 0 ≤ x i) (hf : Feasible (x ∘ principalIndex)) (hq : value x terms = 0) :
    0 < quadratic (gap axes x) := by
  rw [quadratic_formula]
  apply mul_pos (by norm_num)
  by_cases hall : ∀ i, x (principalIndex i) ≤ 1
  · exact k_small x hx (hall 0) (hall 1) (hall 2)
  push Not at hall
  obtain ⟨i,hi⟩ := hall
  have hs := hf.star (fun j => hx (principalIndex j)) i
  have he := sum_complement (x ∘ principalIndex) i
  have hp : (x ∘ principalIndex) 0+(x ∘ principalIndex) 1+(x ∘ principalIndex) 2 = x 0+x 1+x 2 := rfl
  rw [hp] at he
  fin_cases i
  · change 1 < x 0 at hi
    change (∑ j ∈ Finset.univ.erase (0 : Fin 3), (x ∘ principalIndex) j)+x 0 = x 0+x 1+x 2 at he
    change x 0*(∑ j ∈ Finset.univ.erase (0 : Fin 3), (x ∘ principalIndex) j) < 1 at hs
    rw [show (∑ j ∈ Finset.univ.erase (0 : Fin 3), (x ∘ principalIndex) j) = x 1+x 2 by linarith only [he]] at hs
    exact k_large x hx hi hs hq
  · change 1 < x 1 at hi
    change (∑ j ∈ Finset.univ.erase (1 : Fin 3), (x ∘ principalIndex) j)+x 1 = x 0+x 1+x 2 at he
    change x 1*(∑ j ∈ Finset.univ.erase (1 : Fin 3), (x ∘ principalIndex) j) < 1 at hs
    rw [show (∑ j ∈ Finset.univ.erase (1 : Fin 3), (x ∘ principalIndex) j) = x 2+x 0 by linarith only [he]] at hs
    rw [← k_rotate x]
    exact k_large (x ∘ rotate) (fun j => hx (rotate j)) hi hs ((PrincipalTriangleCharts.rotation x).trans hq)
  · change 1 < x 2 at hi
    change (∑ j ∈ Finset.univ.erase (2 : Fin 3), (x ∘ principalIndex) j)+x 2 = x 0+x 1+x 2 at he
    change x 2*(∑ j ∈ Finset.univ.erase (2 : Fin 3), (x ∘ principalIndex) j) < 1 at hs
    rw [show (∑ j ∈ Finset.univ.erase (2 : Fin 3), (x ∘ principalIndex) j) = x 0+x 1 by linarith only [he]] at hs
    calc
      0 < k ((x ∘ rotate) ∘ rotate) := k_large ((x ∘ rotate) ∘ rotate) (fun j => hx (rotate (rotate j))) hi hs
        ((PrincipalTriangleCharts.rotation (x ∘ rotate)).trans ((PrincipalTriangleCharts.rotation x).trans hq))
      _ = k x := by rw [k_rotate,k_rotate]

theorem quadratic_root_pos (z : Parameters) : 0 < quadratic (gap axes (scaleAt z (root z))) := by
  apply quadratic_pos _ _ _ (root_value_zero z)
  · intro i
    have hi := (input_pos z i).le
    have hr : 0 < root z := SignedRadialRoot.root_pos (shape z)
    by_cases hm : i ∈ moving
    · simpa only [scaleAt,CrossedScalePolynomial.scale,if_pos hm] using
        mul_nonneg hr.le hi
    · simpa only [scaleAt,CrossedScalePolynomial.scale,if_neg hm] using hi
  · have h : scaleAt z (root z) ∘ principalIndex = input z ∘ principalIndex := by
      funext i
      have hh : principalIndex i ∉ moving := by revert i; decide +kernel
      simp [Function.comp_apply,scaleAt,CrossedScalePolynomial.scale,hh]
    rw [h,input_prefix]
    exact z.1.property.2

end

end OMA.MDO4.PrincipalTriangleRoots
