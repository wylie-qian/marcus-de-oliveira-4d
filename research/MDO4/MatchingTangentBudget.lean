import MDO4.GaleMatchingCoordinates
import MDO4.MatchingDetCertificate
import MDO4.BudgetSymmetry
import MDO4.SectionSupportTable
import MDO4.SixSectionData

/-! A fixed Hessian direction and two nonzero matching products exclude a closed face. -/
namespace OMA.MDO4.MatchingTangentBudget

open scoped BigOperators Matrix
open Matrix
open SpectralCubic (coordinates ones polar cubic)
open SpectralMatching (basisIndex hessian)
open GaleMatchingCoordinates (matching linear extend bracketProduct)
open BlockGapCoordinates (exceptional exceptionalInt ordinary ordinaryInt)
open BlockGapRelabel (Mat rankTwoGap)

private def support : Fin 2 → Finset (Fin 13) :=
  ![{0,3,4,5,6,7,8,11,12}, {0,3,4,5,7,10,12}]

private def target : Fin 2 → Fin 105 := ![0,39]

private def direction : Fin 2 → Fin 14 → ℤ :=
  ![![1,1,0,0,0,1,1,0,0,0,0,0,0,0], ![0,0,0,0,0,1,1,0,0,0,1,1,0,1]]

private def auxiliary (k : Fin 2) : Fin 2 → Fin 105 := ![![1,15], ![4,40]] k

private def orientation : Fin 2 → ℤ := ![1,-1]

private def exceptionalVector : Fin 14 → ℤ := exceptionalInt ∘ basisIndex

private def ordinaryVector (i : Fin 13) : Fin 14 → ℤ := ordinaryInt i ∘ basisIndex

private def heightWeight (k : Fin 2) : ℤ := ![1,0] k

private def exceptionalWeight (k : Fin 2) : ℤ := ![0,-1] k

private def ordinaryWeight (k : Fin 2) (i : Fin 13) : ℤ := if k = 1 ∧ i = 5 then -1 else 0

private theorem height_checks (k : Fin 2) :
    extend (ones : Fin 14 → ℤ) (target k) = 0 ∧
    ∀ j, (hessian (ones : Fin 14 → ℤ) *ᵥ direction k) j = heightWeight k * linear (target k) j := by
  fin_cases k <;> decide +kernel

private theorem exceptional_checks (k : Fin 2) :
    extend exceptionalVector (target k) = 0 ∧
    ∀ j, (hessian exceptionalVector *ᵥ direction k) j = exceptionalWeight k * linear (target k) j := by
  fin_cases k <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem ordinary_checks (k : Fin 2) : ∀ i ∈ support k,
    extend (ordinaryVector i) (target k) = 0 ∧
    ∀ j, (hessian (ordinaryVector i) *ᵥ direction k) j = ordinaryWeight k i * linear (target k) j := by
  fin_cases k <;> decide +kernel

private theorem auxiliary_checks (k : Fin 2) (a : Fin 2) :
    extend (ones : Fin 14 → ℤ) (auxiliary k a) = 0 ∧
    orientation a * extend exceptionalVector (auxiliary k a) = -1 ∧
    ∀ i ∈ support k, orientation a * extend (ordinaryVector i) (auxiliary k a) ≤ 0 := by
  fin_cases k <;> fin_cases a <;> decide +kernel

private theorem cover_edges (k : Fin 2) : ∀ e : Fin 8 × Fin 8,
    e ∈ matching (target k) → ∃ a, e ∈ matching (auxiliary k a) := by
  fin_cases k <;> decide +kernel

private def liftVector (x : Fin 14 → ℤ) : Fin 14 → ℝ := fun i => x i

private theorem lift_extend (x : Fin 14 → ℤ) (m : Fin 105) :
    extend (liftVector x) m = ((extend x m : ℤ) : ℝ) := by
  simp only [extend, liftVector, Int.cast_sum, Int.cast_mul, Int.cast_id]

private theorem lift_ones : liftVector (ones : Fin 14 → ℤ) = (ones : Fin 14 → ℝ) := by
  funext i
  simp [liftVector, ones]

private theorem lift_action (x v : Fin 14 → ℤ) :
    hessian (liftVector x) *ᵥ liftVector v = liftVector (hessian x *ᵥ v) := by
  have hm := MatchingDetCertificate.map_hessian (Int.castRingHom ℝ) x
  change (hessian x).map (Int.castRingHom ℝ) = hessian (liftVector x) at hm
  rw [← hm]
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, liftVector, Int.cast_sum, Int.cast_mul]
  rfl

private noncomputable def evaluation (m : Fin 105) : (Fin 14 → ℝ) →ₗ[ℝ] ℝ where
  toFun x := extend x m
  map_add' x y := by
    simp only [extend, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [extend, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

private noncomputable def action (v : Fin 14 → ℝ) : (Fin 14 → ℝ) →ₗ[ℝ] (Fin 14 → ℝ) :=
  Matrix.mulVecLin (hessian v)

private theorem action_eq (v x : Fin 14 → ℝ) : action v x = hessian x *ᵥ v :=
  SpectralCubic.hessian_mulVec_swap v x

private theorem extend_im (z : Fin 14 → ℂ) (m : Fin 105) :
    (extend z m).im = extend (fun i => (z i).im) m := by
  simp only [extend, Complex.im_sum, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    zero_mul, add_zero]

/-- A Hessian image cannot contain a nonzero matching direction whose real part vanishes. -/
theorem no_pure_matching (A : Mat) (hA : A.rank ≤ 2) (m : Fin 105)
    (b : Fin 14 → ℝ) (c : ℝ) (hc : c ≠ 0)
    (himage : hessian (fun i => (coordinates A i).re) *ᵥ b = c • (fun i => (linear m i : ℝ)))
    (hreal : extend (fun i => (coordinates A i).re) m = 0)
    (haux : ∀ e ∈ matching m, ∃ n, e ∈ matching n ∧ extend (fun i => (coordinates A i).re) n ≠ 0) :
    False := by
  let x := fun i => (coordinates A i).re
  let y := fun i => (coordinates A i).im
  have hy : hessian x *ᵥ y = 0 :=
    (SpectralCubic.real_imag_quadrics _ (SpectralCubic.hessian_coordinates_of_rank_le_two A hA)).1
  have hpair : y ⬝ᵥ (hessian x *ᵥ b) = 0 := by
    have he := SpectralCubic.polar_exchange_outer y x b
    simp only [polar, hy, dotProduct_zero] at he
    exact he
  have him : extend y m = 0 := by
    rw [himage, dotProduct_smul, smul_eq_mul] at hpair
    have he := (mul_eq_zero.mp hpair).resolve_left hc
    simpa only [extend, dotProduct, mul_comm] using he
  have hz : extend (coordinates A) m = 0 := Complex.ext
    (by simpa only [GaleMatchingCoordinates.extend_re, Complex.zero_re] using hreal)
    (by simpa only [extend_im, Complex.zero_im] using him)
  obtain ⟨P, hP⟩ := GaleMatchingCoordinates.exists_bracket_products_complex A hA
  have hnonzero (e : Fin 8 × Fin 8) (he : e ∈ matching m) :
      PairedMatchingDiscriminant.bracket P e.1 e.2 ≠ 0 := by
    obtain ⟨n, hn, hh⟩ := haux e he
    intro he0
    have he1 : bracketProduct P (matching n) = 0 := by
      unfold bracketProduct
      exact List.prod_eq_zero (List.mem_map.mpr ⟨e, hn, he0⟩)
    rw [hP] at he1
    exact hh (by rw [← GaleMatchingCoordinates.extend_re, he1, Complex.zero_re])
  have hh : bracketProduct P (matching m) ≠ 0 := by
    unfold bracketProduct
    apply List.prod_ne_zero
    intro ha
    obtain ⟨e, he, hzero⟩ := List.mem_map.mp ha
    exact hnonzero e he hzero
  exact hh ((hP m).trans hz)

private noncomputable def gap (k : Fin 2) (x : Fin 13 → ℝ) : Fin 14 → ℝ :=
  liftVector exceptionalVector + ∑ i ∈ support k, x i • liftVector (ordinaryVector i)

private abbrev GapData (A : Mat) (M μ : ℝ) (x : Fin 13 → ℝ) :=
  ∀ p, rankTwoGap A M p = μ * (exceptional p + ∑ i, x i * ordinary i p)

private theorem real_coordinates (k : Fin 2) {A : Mat} {M μ : ℝ} {x : Fin 13 → ℝ}
    (hg : GapData A M μ x) (hz : ∀ i ∉ support k, x i = 0) :
    (fun i => (coordinates A i).re) = M • ones - μ • gap k x := by
  funext j
  have hsum : (∑ i ∈ support k, x i * ordinary i (basisIndex j)) =
      ∑ i, x i * ordinary i (basisIndex j) :=
    Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by simp [hz i hi]
  have h := hg (basisIndex j)
  change M - (coordinates A j).re = μ * (exceptional (basisIndex j) + ∑ i, x i * ordinary i (basisIndex j)) at h
  simp only [gap, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, ones, mul_one]
  change (coordinates A j).re = M - μ * (exceptional (basisIndex j) + ∑ i ∈ support k, x i * ordinary i (basisIndex j))
  rw [hsum]
  linear_combination -h

private theorem lift_profile (k : Fin 2) (v : Fin 14 → ℤ) (c : ℤ)
    (h : ∀ j, (hessian v *ᵥ direction k) j = c * linear (target k) j) :
    action (liftVector (direction k)) (liftVector v) = (c : ℝ) • (fun j => (linear (target k) j : ℝ)) := by
  rw [action_eq, lift_action]
  ext j
  simp only [liftVector, Pi.smul_apply, smul_eq_mul, h, Int.cast_mul]

private noncomputable def scalar (k : Fin 2) (M μ : ℝ) (x : Fin 13 → ℝ) : ℝ :=
  M * heightWeight k - μ * ((exceptionalWeight k : ℝ) + ∑ i ∈ support k, x i * ordinaryWeight k i)

private theorem action_gap (k : Fin 2) (M μ : ℝ) (x : Fin 13 → ℝ) :
    hessian (M • ones - μ • gap k x) *ᵥ liftVector (direction k) =
      scalar k M μ x • (fun j => (linear (target k) j : ℝ)) := by
  rw [← action_eq]
  simp only [gap, map_sub, map_smul, map_add, map_sum]
  rw [← lift_ones, lift_profile k _ _ (height_checks k).2,
    lift_profile k _ _ (exceptional_checks k).2]
  have hsum : (∑ i ∈ support k, x i • action (liftVector (direction k)) (liftVector (ordinaryVector i))) =
      ∑ i ∈ support k, x i • ((ordinaryWeight k i : ℝ) • (fun j => (linear (target k) j : ℝ))) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [lift_profile k _ _ (ordinary_checks k i hi).2]
  rw [hsum]
  ext j
  simp only [scalar, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
    ← mul_assoc, ← Finset.sum_mul]
  ring

private theorem evaluation_gap (k : Fin 2) (M μ : ℝ) (x : Fin 13 → ℝ) (m : Fin 105) :
    extend (M • ones - μ • gap k x) m =
      M * ((extend ones m : ℤ) : ℝ) - μ *
        (((extend exceptionalVector m : ℤ) : ℝ) + ∑ i ∈ support k, x i * ((extend (ordinaryVector i) m : ℤ) : ℝ)) := by
  change evaluation m (M • ones - μ • gap k x) = _
  simp only [gap, map_sub, map_smul, map_add, map_sum, smul_eq_mul]
  rw [← lift_ones]
  change M * extend (liftVector ones) m - μ *
    (extend (liftVector exceptionalVector) m + ∑ i ∈ support k, x i * extend (liftVector (ordinaryVector i)) m) = _
  simp only [lift_extend]

private theorem target_real (k : Fin 2) (M μ : ℝ) (x : Fin 13 → ℝ) :
    extend (M • ones - μ • gap k x) (target k) = 0 := by
  rw [evaluation_gap, (height_checks k).1, (exceptional_checks k).1]
  have hsum : (∑ i ∈ support k, x i * ((extend (ordinaryVector i) (target k) : ℤ) : ℝ)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [(ordinary_checks k i hi).1, Int.cast_zero, mul_zero]
  simp [hsum]

private theorem auxiliary_real_ne (k : Fin 2) (a : Fin 2) (M μ : ℝ) (x : Fin 13 → ℝ)
    (hμ : 0 < μ) (hx : ∀ i, 0 ≤ x i) :
    extend (M • ones - μ • gap k x) (auxiliary k a) ≠ 0 := by
  obtain ⟨h₀,h₁,h₂⟩ := auxiliary_checks k a
  rw [evaluation_gap, h₀, Int.cast_zero, mul_zero, zero_sub]
  let w : ℝ := orientation a
  have he : w * ((extend exceptionalVector (auxiliary k a) : ℤ) : ℝ) = -1 := by
    dsimp only [w]
    exact_mod_cast h₁
  have hs : (∑ i ∈ support k, w * (x i * ((extend (ordinaryVector i) (auxiliary k a) : ℤ) : ℝ))) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i hi
    rw [mul_left_comm]
    exact mul_nonpos_of_nonneg_of_nonpos (hx i) (by dsimp only [w]; exact_mod_cast h₂ i hi)
  intro hz
  have hp := (mul_eq_zero.mp (neg_eq_zero.mp hz)).resolve_left hμ.ne'
  have ht := congrArg (fun z : ℝ => w*z) hp
  rw [mul_add, he, Finset.mul_sum, mul_zero] at ht
  linarith only [ht, hs]

private def cubicGap (a b c d e f g h i : ℝ) : Fin 14 → ℝ :=
  ![a+b+c+d+e+2,a+b+c+1,b+e+f+1,b+f+h+1,b,a+d+e+1,a,e,h,g,e+f+i+1,f,0,i]

private def axisMask : Fin 14 → Finset (Fin 13) :=
  ![{0,3,4,5,6},{0,3,4},{3,6,7},{3,7,11},{3},{0,5,6},{0},{6},{11},{8},
    {6,7,12},{7},∅,{12}]

private def exceptionalValues : Fin 14 → ℤ := ![2,1,1,1,0,1,0,0,0,0,1,0,0,0]

private theorem cubic_values (j : Fin 14) : exceptionalVector j = exceptionalValues j ∧
    ∀ i ∈ support 0, ordinaryVector i j = if i ∈ axisMask j then 1 else 0 := by
  fin_cases j <;> decide +kernel

private theorem gap_zero_eq (x : Fin 13 → ℝ) : gap 0 x =
    cubicGap (x 0) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 11) (x 12) := by
  funext j
  have hsum : (∑ i ∈ support 0, x i * (ordinaryVector i j : ℝ)) =
      ∑ i ∈ support 0, if i ∈ axisMask j then x i else 0 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [(cubic_values j).2 i hi]
    split <;> simp
  simp only [gap, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, liftVector,
    (cubic_values j).1, hsum]
  fin_cases j <;> simp (disch := decide) [cubicGap, exceptionalValues, support, axisMask, Finset.sum_insert] <;> ring

set_option maxRecDepth 12000 in
set_option maxHeartbeats 23000000 in
private theorem cubic_expansion (a b c d e f g h i : ℝ) : cubic (cubicGap a b c d e f g h i) =
    6*(1+b+c+d+e+f+g+h+i+b*c*(d+e+1)+b*d*(e+i+1)+b*e*(g+1)+b*g*(i+1)+b*i+
      c*d*(e+f+1)+c*e*(h+1)+c*f*(h+1)+c*h+d*e+d*f*(i+1)+d*i+e*g*(h+1)+e*h+
      f*g*(h+i+1)+f*h*(i+1)+f*i+g*h*(i+1)+g*i+h*i) := by
  simp [cubicGap, cubic, polar, hessian, Matrix.mulVec, dotProduct, SpectralMatching.sum14]
  ring

private theorem height_ne_zero {A : Mat} {M μ : ℝ} {x : Fin 13 → ℝ}
    (hA : A.rank ≤ 2) (hμ : 0 < μ) (hx : ∀ i, 0 ≤ x i)
    (hg : GapData A M μ x) (hz : ∀ i ∉ support 0, x i = 0) : M ≠ 0 := by
  have hpos : 0 < cubic (gap 0 x) := by
    rw [gap_zero_eq, cubic_expansion]
    have h₃ := hx 3
    have h₄ := hx 4
    have h₅ := hx 5
    have h₆ := hx 6
    have h₇ := hx 7
    have h₈ := hx 8
    have h₁₁ := hx 11
    have h₁₂ := hx 12
    positivity
  have hscale : cubic (μ • gap 0 x) = μ^3 * cubic (gap 0 x) := by
    simp only [cubic, polar, SpectralCubic.hessian_smul, smul_mulVec, mulVec_smul,
      smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  intro hM
  have hc := (SpectralCubic.real_constraints_of_rank_le_two A hA).1
  rw [real_coordinates 0 hg hz, SpectralCubic.cubic_negShift, hM, mul_zero, zero_mul, zero_sub, hscale] at hc
  exact (neg_ne_zero.mpr (mul_pos (pow_pos hμ _) hpos).ne') hc

private theorem scalar_ne (k : Fin 2) (M μ : ℝ) (x : Fin 13 → ℝ)
    (hμ : 0 < μ) (hx : ∀ i, 0 ≤ x i) (hM : k = 0 → M ≠ 0) : scalar k M μ x ≠ 0 := by
  fin_cases k
  · simpa [scalar, heightWeight, exceptionalWeight, ordinaryWeight] using hM (by rfl)
  · change scalar 1 M μ x ≠ 0
    have hs : (∑ i ∈ support 1, x i * (ordinaryWeight 1 i : ℝ)) = - x 5 := by
      rw [Finset.sum_eq_single 5]
      · simp [ordinaryWeight]
      · intro b _ hb
        simp [ordinaryWeight,hb]
      · intro h
        exact (h (by decide +kernel)).elim
    rw [show scalar 1 M μ x = μ*(1+x 5) by simp [scalar, heightWeight, exceptionalWeight, hs]; ring]
    exact (mul_pos hμ (add_pos_of_pos_of_nonneg zero_lt_one (hx 5))).ne'

/-- No rank-two realization occurs on either closed face, even before a unitary budget is imposed. -/
theorem no_matching_gap (k : Fin 2) (A : Mat) (M μ : ℝ) (x : Fin 13 → ℝ)
    (hA : A.rank ≤ 2) (hμ : 0 < μ) (hx : ∀ i, 0 ≤ x i) (hg : GapData A M μ x)
    (hz : ∀ i ∉ support k, x i = 0) : False := by
  have hheight : k = 0 → M ≠ 0 := by
    intro hk
    subst k
    exact height_ne_zero hA hμ hx hg hz
  apply no_pure_matching A hA (target k) (liftVector (direction k)) (scalar k M μ x) (scalar_ne k M μ x hμ hx hheight)
  · rw [real_coordinates k hg hz, action_gap]
  · rw [real_coordinates k hg hz, target_real]
  · intro e he
    obtain ⟨a, ha⟩ := cover_edges k e he
    exact ⟨auxiliary k a, ha, by rw [real_coordinates k hg hz]; exact auxiliary_real_ne k a M μ x hμ hx⟩

open BudgetSymmetry (BudgetOn budgetOn_map_iff)
open SectionSupportTable (activeSet)

private theorem budgetOn_face (k : Fin 2) {S : Finset (Fin 13)} (hS : S ⊆ support k) : BudgetOn S := by
  intro U A M μ x hA hμ hx hg hsupp _
  exfalso
  apply no_matching_gap k A M μ x hA hμ hx hg
  intro i hi
  apply le_antisymm _ (hx i)
  apply le_of_not_gt
  intro hp
  apply hi
  apply hS
  rw [← hsupp]
  simpa [SevenContactTarget.positiveSupport] using hp

/-- The closed sections covered by the two fixed Hessian directions. -/
def cases : Finset (Fin 103) := {47,49,51,52,53,56,60,65,67,68,73,74,83,89,90,91,92,95,97}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
private theorem row_checks (j : Fin 103) (hj : j ∈ cases) :
    ∃ k r, (activeSet (SixSectionData.axes j)).map (ContactOrbitData.axis r).toEmbedding ⊆ support k := by
  simp only [cases, Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide +kernel

/-- The same obstruction covers every subface of a listed section. -/
theorem budgetOn_subset (j : Fin 103) (hj : j ∈ cases) {S : Finset (Fin 13)}
    (hS : S ⊆ activeSet (SixSectionData.axes j)) : BudgetOn S := by
  obtain ⟨k,r,hr⟩ := row_checks j hj
  exact (budgetOn_map_iff r S).mp (budgetOn_face k ((Finset.map_subset_map.mpr hS).trans hr))

theorem budgetOn (j : Fin 103) (hj : j ∈ cases) : BudgetOn (activeSet (SixSectionData.axes j)) :=
  budgetOn_subset j hj (Finset.Subset.refl _)

end OMA.MDO4.MatchingTangentBudget
