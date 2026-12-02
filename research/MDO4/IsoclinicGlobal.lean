import MDO4.SpectralMatching

/-! A uniform separation of the thirteen gaps for four-dimensional H2 spectral
scores. We eliminate the height parameter from the cubic before applying
continuity of the Hessian determinant. -/

namespace OMA.MDO4.IsoclinicGlobal

open scoped BigOperators Matrix
open Matrix SpectralMatching

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

private abbrev Vec (K : Type*) := Fin 14 → K
private abbrev Mat (K : Type*) := Matrix (Fin 14) (Fin 14) K

private def ones {K : Type*} [One K] : Vec K := fun _ => 1

private def exceptional {K : Type*} [Semiring K] : Vec K :=
  ![2, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0]

private def cubic {K : Type*} [CommRing K] (x : Vec K) : K :=
  x ⬝ᵥ (hessian x *ᵥ x)

private def altSquare {K : Type*} [CommRing K] (x : Vec K) : K :=
  x ⬝ᵥ (hessian ones *ᵥ x)

private def exclusion {K : Type*} [CommRing K] (x : Vec K) : K :=
  (hessian (cubic x • (ones : Vec K) - (3 * altSquare x) • x)).det

private theorem hessian_swap (x y : Vec ℝ) : hessian x *ᵥ y = hessian y *ᵥ x := by
  ext i
  fin_cases i <;> simp [hessian, mulVec, dotProduct, sum14] <;> ring

private theorem hessian_sub (x y : Vec ℝ) : hessian (x - y) = hessian x - hessian y := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [hessian_swap, sub_mulVec, hessian_swap x, hessian_swap y, mulVec_sub]

private theorem hessian_smul (r : ℝ) (x : Vec ℝ) : hessian (r • x) = r • hessian x := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [hessian_swap, smul_mulVec, hessian_swap x, mulVec_smul]

private theorem hessian_symmetric (x : Vec ℝ) : (hessian x).transpose = hessian x := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem hessian_ones_mulVec_ones : hessian (ones : Vec ℝ) *ᵥ ones = 0 := by
  ext1 i
  fin_cases i <;> simp [hessian, ones, mulVec, dotProduct, sum14] <;> norm_num

private theorem cubic_negShift (x : Vec ℝ) (M : ℝ) :
    cubic (M • ones - x) = 3 * M * altSquare x - cubic x := by
  have hsymm (u v w : Vec ℝ) : u ⬝ᵥ (hessian v *ᵥ w) = w ⬝ᵥ (hessian v *ᵥ u) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hessian_symmetric, dotProduct_comm]
  have hz : ones ⬝ᵥ (hessian ones *ᵥ x) = 0 := by
    rw [hsymm ones ones x, hessian_ones_mulVec_ones, dotProduct_zero]
  have he : ones ⬝ᵥ (hessian x *ᵥ x) = x ⬝ᵥ (hessian ones *ᵥ x) := by
    rw [hsymm ones x x, hessian_swap x ones]
  simp only [cubic, altSquare, hessian_sub, hessian_smul, sub_mulVec, mulVec_sub,
    smul_mulVec, mulVec_smul, hessian_ones_mulVec_ones, smul_zero, sub_dotProduct,
    dotProduct_sub, smul_dotProduct, dotProduct_smul, zero_sub, smul_eq_mul,
    hessian_swap x ones, dotProduct_neg, hz, he, mul_zero]
  ring

private theorem exclusion_of_scores (h : Vec ℝ) (M : ℝ) (hc : cubic h = 0)
    (hd : (hessian h).det = 0) : exclusion (M • ones - h) = 0 := by
  let g : Vec ℝ := M • ones - h
  have hshift : M • ones - g = h := sub_sub_cancel _ _
  have hEq : cubic g = (3 * altSquare g) * M := by
    have hh := cubic_negShift g M
    rw [hshift, hc] at hh
    linarith
  change exclusion g = 0
  rw [exclusion, hEq, mul_smul, ← smul_sub, hshift, hessian_smul,
    Matrix.det_smul, hd, mul_zero]

private theorem exclusion_smul_zero (g : Vec ℝ) (r : ℝ) (hg : exclusion g = 0) :
    exclusion (r • g) = 0 := by
  have c : cubic (r • g) = (r * (r * r)) * cubic g := by
    simp only [cubic, hessian_smul, mulVec_smul, smul_mulVec, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    ring
  have k : altSquare (r • g) = (r * r) * altSquare g := by
    simp only [altSquare, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have hfactor : 3 * ((r * r) * altSquare g) * r =
      (r * (r * r)) * (3 * altSquare g) := by ring
  have ht : cubic (r • g) • (ones : Vec ℝ) - (3 * altSquare (r • g)) • (r • g) =
      (r * (r * r)) • (cubic g • ones - (3 * altSquare g) • g) := by
    simp only [c, k, smul_sub, smul_smul, hfactor]
  rw [exclusion, ht, hessian_smul, Matrix.det_smul]
  change _ * exclusion g = 0
  simp [hg]

open scoped Matrix.Norms.Elementwise in
private theorem continuous_hessian : Continuous (hessian : Vec ℝ → Mat ℝ) := by
  let f : Vec ℝ →ₗ[ℝ] Mat ℝ := {
    toFun := hessian
    map_add' := by
      intro x y
      rw [← sub_neg_eq_add, hessian_sub, ← neg_one_smul ℝ y, hessian_smul,
        neg_one_smul, sub_neg_eq_add]
    map_smul' := hessian_smul }
  exact f.continuous_of_finiteDimensional

private theorem continuous_exclusion : Continuous (exclusion : Vec ℝ → ℝ) := by
  unfold exclusion cubic altSquare
  have h := continuous_hessian
  unfold Matrix.mulVec dotProduct
  fun_prop


/-- Evaluates the identity gap first, then the thirteen selected gaps. -/
def contactMatrix {K : Type*} [Ring K] : Mat K :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
    -1, 1, 2, -1, -1, 1, -1, -1, 1, 0, -1, 0, 1, 1;
    0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 0, -1, 0, 0, -1, 0, 1, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 1, -1, 0, 0, 0, -1, 1, 0, 1;
    0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
    -1, 1, 1, 0, -1, 1, -1, 0, 0, 0, -1, 0, 1, 1;
    -1, 1, 1, -1, 0, 1, -1, -1, 1, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

private def contactInverse2 {K : Type*} [Ring K] : Mat K :=
  !![2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 1, -1, -1, 1, 1, -1, -1, 0, 0, 2, 0, 0, 0;
    1, -1, -1, 1, 1, -1, -1, 1, 2, 0, 0, 0, 0, 0;
    1, -1, -1, -1, 1, -1, -1, -1, 2, 0, 2, 0, 2, 0;
    0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 1, -1, -1, -1, -1, 1, 1, 0, 0, 0, 2, 0, 0;
    0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0;
    1, -1, -1, -1, -1, -1, -1, 1, 2, 0, 0, 2, 0, 2;
    0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0;
    0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]

private def baseHessianInverse2 {K : Type*} [Ring K] : Mat K :=
  !![1, 0, 0, -1, 0, 0, 1, 0, 0, 0, -1, 0, 1, 0;
    0, 0, 0, 0, 0, -2, 0, 0, 0, 0, -2, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0;
    -1, 0, 0, 0, 1, -2, -1, -1, -1, -1, -2, -1, -1, -1;
    0, 0, 0, 1, -1, 0, 0, 1, 1, -1, -1, 1, 0, -1;
    0, -2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 0, 0, -1, 0, 0, 1, 0, 0, 0, -1, 0, -1, 0;
    0, 0, 0, -1, 1, 0, 0, -1, -1, -1, 1, 1, 0, 1;
    0, 0, 0, -1, 1, 0, 0, -1, -1, -1, -1, -1, -2, 1;
    0, 0, -2, -1, -1, 0, 0, -1, -1, -1, -1, 1, 0, -1;
    -1, -2, 0, -2, -1, 0, -1, 1, -1, -1, 0, -1, -1, -1;
    0, 0, 0, -1, 1, 0, 0, 1, -1, 1, -1, -1, 0, -1;
    1, 0, 0, -1, 0, 0, -1, 0, -2, 0, -1, 0, 1, -2;
    0, 0, 0, -1, -1, 0, 0, 1, 1, -1, -1, -1, -2, -1]

private theorem contact_left_inverse_int :
    (contactInverse2 : Mat ℤ) * contactMatrix = (2 : ℤ) • (1 : Mat ℤ) := by
  decide +kernel

private theorem base_left_inverse_int :
    (baseHessianInverse2 : Mat ℤ) * hessian (ones - exceptional) = (2 : ℤ) • (1 : Mat ℤ) := by
  decide +kernel

private noncomputable def complexContactScores (c : Fin 4 → ℂ) (α β : ℂ) : Vec ℂ :=
  let p := fun a b d : Fin 4 => c a * (1 + c b) * (α + β * c d)
  ![p 0 1 2, p 1 0 3, p 2 3 0, p 3 2 1, p 0 3 1, p 2 1 3, p 3 0 2, p 1 2 0, p 2 0 3, p 1 3 0, p 3 2 0, p 2 3 1, p 1 2 3, p 3 0 1]

/-- The scores in the order of the identity and thirteen contacts. -/
noncomputable def contactScores (c : Fin 4 → ℂ) (α β : ℂ) : Fin 14 → ℝ :=
  fun i => (complexContactScores c α β i).re

private theorem matrix_left_inverse_realification (A B : Mat ℤ)
    (h : A * B = (2 : ℤ) • (1 : Mat ℤ)) :
    (A.map fun z => (z : ℝ)) * (B.map fun z => (z : ℝ)) = (2 : ℝ) • (1 : Mat ℝ) := by
  ext i j
  have hz := congrArg (fun M : Mat ℤ => (M i j : ℝ)) h
  simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite] using hz

private theorem contact_left_inverse_real :
    (contactInverse2 : Mat ℝ) * contactMatrix = (2 : ℝ) • (1 : Mat ℝ) := by
  have hA : (contactInverse2 : Mat ℤ).map (fun z => (z : ℝ)) = (contactInverse2 : Mat ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.map_apply, contactInverse2]
  have hB : (contactMatrix : Mat ℤ).map (fun z => (z : ℝ)) = (contactMatrix : Mat ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.map_apply, contactMatrix]
  simpa only [hA, hB] using
    matrix_left_inverse_realification contactInverse2 contactMatrix contact_left_inverse_int

private theorem base_left_inverse_real :
    (baseHessianInverse2 : Mat ℝ) * hessian (ones - exceptional) = (2 : ℝ) • (1 : Mat ℝ) := by
  have hA : (baseHessianInverse2 : Mat ℤ).map (fun z => (z : ℝ)) = (baseHessianInverse2 : Mat ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.map_apply, baseHessianInverse2]
  have hB : (hessian (K := ℤ) (ones - exceptional)).map (fun z : ℤ => (z : ℝ)) =
      hessian (K := ℝ) (ones - exceptional) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.map_apply, hessian, ones, exceptional, Pi.sub_apply] <;> norm_num
  simpa only [hA, hB] using
    matrix_left_inverse_realification baseHessianInverse2 (hessian (K := ℤ) (ones - exceptional))
      base_left_inverse_int

private theorem exclusion_exceptional : exclusion (exceptional : Vec ℝ) ≠ 0 := by
  have hc : cubic (exceptional : Vec ℝ) = 6 := by
    simp [cubic, hessian, exceptional, mulVec, dotProduct, sum14]
    norm_num
  have hk : altSquare (exceptional : Vec ℝ) = 2 := by
    simp [altSquare, hessian, exceptional, ones, mulVec, dotProduct, sum14]
    norm_num
  have hd : (hessian ((ones : Vec ℝ) - exceptional)).det ≠ 0 := by
    intro hz
    have hm := congrArg Matrix.det base_left_inverse_real
    rw [Matrix.det_mul, hz, mul_zero, Matrix.det_smul, Matrix.det_one, mul_one] at hm
    norm_num at hm
  unfold exclusion
  rw [hc, hk, show (3 : ℝ) * 2 = 6 by norm_num, ← smul_sub, hessian_smul, Matrix.det_smul]
  exact mul_ne_zero (by positivity) hd

private noncomputable def recover (y : Vec ℝ) : Vec ℝ :=
  (1 / 2 : ℝ) • (contactInverse2 : Mat ℝ) *ᵥ y

private theorem recover_contact (x : Vec ℝ) : recover (contactMatrix *ᵥ x) = x := by
  unfold recover
  rw [mulVec_mulVec, contact_left_inverse_real, smul_mulVec, one_mulVec, smul_smul]
  norm_num

private theorem continuous_recover : Continuous recover := by
  unfold recover mulVec dotProduct
  fun_prop

private theorem contacts_ones : (contactMatrix : Mat ℝ) *ᵥ ones = ones := by
  ext1 i
  fin_cases i <;> simp [contactMatrix, ones, mulVec, dotProduct, sum14]
  norm_num

private theorem contacts_exceptional : (contactMatrix : Mat ℝ) *ᵥ exceptional = Fin.cons 2 0 := by
  ext1 i
  fin_cases i <;>
    simp [contactMatrix, exceptional, mulVec, dotProduct, sum14] <;> norm_num <;> rfl

private theorem contacts_of_scores (c : Fin 4 → ℂ) (α β : ℂ) :
    (contactMatrix : Mat ℝ) *ᵥ realScores c α β = contactScores c α β := by
  have hc : (contactMatrix : Mat ℂ) *ᵥ scores c α β = complexContactScores c α β := by
    ext1 i
    fin_cases i <;> simp [contactMatrix, complexContactScores, scores, mulVec, dotProduct, sum14] <;> ring
  have hreal (i j : Fin 14) :
      ((contactMatrix : Mat ℝ) i j : ℂ) = (contactMatrix : Mat ℂ) i j := by
    fin_cases i <;> fin_cases j <;> simp [contactMatrix]
  ext1 i
  rw [contactScores, ← hc]
  simp only [mulVec, dotProduct, Complex.re_sum, realScores]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hreal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- The cubic and its singular Hessian rule out a neighborhood of the exceptional
gap ray. The lower bound is uniform over the spectrum and support direction. -/
theorem exists_contact_gap_bound :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (c : Fin 4 → ℂ) (α β : ℂ) (M : ℝ),
      (∀ i, contactScores c α β i ≤ M) →
        ε * (M - contactScores c α β 0) ≤
          ∑ i : Fin 13, (M - contactScores c α β i.succ) := by
  let F : Vec ℝ → ℝ := exclusion ∘ recover
  have hopen : IsOpen {y | F y ≠ 0} := isOpen_ne.preimage (continuous_exclusion.comp continuous_recover)
  have hcenter : Fin.cons 2 (0 : Fin 13 → ℝ) ∈ {y | F y ≠ 0} := by
    change F (Fin.cons 2 0) ≠ 0
    rw [← contacts_exceptional]
    simpa [F, recover_contact] using exclusion_exceptional
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen _ hcenter
  refine ⟨δ / 2, by positivity, ?_⟩
  intro c α β M hM
  let x := realScores c α β
  let g : Vec ℝ := M • ones - x
  let y : Vec ℝ := contactMatrix *ᵥ g
  have hy (i : Fin 14) : y i = M - contactScores c α β i := by
    simp [y, g, x, mulVec_sub, mulVec_smul, contacts_of_scores, contacts_ones, ones, smul_eq_mul]
  simp only [← hy]
  have hnonneg (i : Fin 14) : 0 ≤ y i := by
    rw [hy]
    exact sub_nonneg.mpr (hM i)
  by_cases h0 : y 0 = 0
  · simp only [h0, mul_zero]
    exact Finset.sum_nonneg fun i _ => hnonneg i.succ
  have h0pos := lt_of_le_of_ne (hnonneg 0) (fun h => h0 h.symm)
  by_contra! hsmall
  let r := 2 / y 0
  let z : Vec ℝ := r • y
  have hz : z ∈ Metric.ball (Fin.cons 2 0) δ := by
    rw [Metric.mem_ball, dist_pi_lt_iff hδ]
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [z, r, smul_eq_mul, div_mul_cancel₀ _ h0, hδ]
    · have hzj : y j.succ ≤ ∑ j : Fin 13, y j.succ :=
        Finset.single_le_sum (f := fun j : Fin 13 => y j.succ) (fun i _ => hnonneg i.succ) (Finset.mem_univ j)
      simp only [Fin.cons_succ, Pi.zero_apply, Real.dist_eq, sub_zero, z, Pi.smul_apply, smul_eq_mul]
      rw [abs_of_nonneg (mul_nonneg (by dsimp [r]; positivity) (hnonneg j.succ))]
      dsimp [r]
      rw [div_mul_eq_mul_div, div_lt_iff₀ h0pos]
      linarith
  have herr : F z ≠ 0 := hball hz
  apply herr
  change exclusion (recover z) = 0
  have hrec : recover z = r • g := by
    have hh : z = contactMatrix *ᵥ (r • g) := by simp [z, y, mulVec_smul]
    rw [hh, recover_contact]
  rw [hrec]
  obtain ⟨hc, hd⟩ := real_score_constraints c α β
  exact exclusion_smul_zero g r (exclusion_of_scores x M hc hd)

end OMA.MDO4.IsoclinicGlobal
