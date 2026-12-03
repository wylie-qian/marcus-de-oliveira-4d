import MDO4.SpectralCubic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! The constant Hessian has positive index at most two. At a positive height,
a two-dimensional Hessian kernel with positive Gram determinant has a negative
definite height form. -/

namespace OMA.MDO4.HeightPositiveIndex

open scoped BigOperators Matrix
open Matrix SpectralCubic SpectralMatching

private abbrev Vec := Fin 14 → ℝ

private def heightCoordinate (i : Fin 14) (y : Vec) : ℝ :=
  (hessian ones *ᵥ y) i

set_option maxHeartbeats 5000000 in
private theorem quadratic_four_coordinates (y : Vec) :
    let X := heightCoordinate 0 y
    let u := heightCoordinate 2 y
    let Z := heightCoordinate 3 y
    let v := heightCoordinate 6 y
    quadratic y = -2*X^2 - 2*X*u + 2*X*v + 2*u*Z + 2*u*v + 2*Z^2 := by
  simp [quadratic, polar, heightCoordinate, hessian, ones, mulVec, dotProduct, sum14]
  ring

private noncomputable def heightPair : Vec →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun y := ![heightCoordinate 3 y, heightCoordinate 2 y + heightCoordinate 6 y]
  map_add' y z := by
    ext i
    fin_cases i <;> simp [heightCoordinate, mulVec_add, add_assoc, add_left_comm]
  map_smul' a y := by
    ext i
    fin_cases i <;> simp [heightCoordinate, mulVec_smul, smul_eq_mul, mul_add]

private theorem quadratic_nonpos_of_heightPair_eq_zero (y : Vec) (hy : heightPair y = 0) :
    quadratic y ≤ 0 := by
  have hZ : heightCoordinate 3 y = 0 := congrFun hy 0
  have huv : heightCoordinate 2 y + heightCoordinate 6 y = 0 := congrFun hy 1
  have hv : heightCoordinate 6 y = -heightCoordinate 2 y := by linarith only [huv]
  rw [quadratic_four_coordinates, hZ, hv]
  nlinarith only [sq_nonneg (heightCoordinate 0 y + heightCoordinate 2 y)]

/-- Any real family on which the constant Hessian is positive definite has dimension at most two. -/
theorem finrank_le_two_of_positive_map {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V →ₗ[ℝ] Vec) (hpos : ∀ v : V, v ≠ 0 → 0 < quadratic (L v)) :
    Module.finrank ℝ V ≤ 2 := by
  have hinj : Function.Injective (heightPair.comp L) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    by_contra hn
    exact (hpos v hn).not_ge (quadratic_nonpos_of_heightPair_eq_zero (L v) hv)
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_injective hinj

private theorem quadratic_pair (p q : Vec) (s t : ℝ) :
    quadratic (s • p + t • q) =
      s^2 * quadratic p + 2*s*t*polar p ones q + t^2 * quadratic q := by
  have hsym := polar_exchange_outer p (ones : Vec) q
  unfold quadratic
  simp only [polar, add_dotProduct, smul_dotProduct, mulVec_add, mulVec_smul,
    dotProduct_add, dotProduct_smul, smul_eq_mul] at hsym ⊢
  rw [← hsym]
  ring

private theorem gram_product_pos (p q : Vec) {s t : ℝ} (hp : quadratic p ≠ 0)
    (hdet : 0 < quadratic p * quadratic q - (polar p ones q)^2)
    (hst : s ≠ 0 ∨ t ≠ 0) : 0 < quadratic p * quadratic (s • p + t • q) := by
  calc
    0 < (quadratic p * s + polar p ones q * t)^2 +
        (quadratic p * quadratic q - (polar p ones q)^2)*t^2 := by
      by_cases ht : t = 0
      · have hs : s ≠ 0 := hst.resolve_right (fun h => h ht)
        simpa [ht] using sq_pos_of_ne_zero (mul_ne_zero hp hs)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hdet (sq_pos_of_ne_zero ht))
    _ = quadratic p * quadratic (s • p + t • q) := by
      rw [quadratic_pair]
      ring

private theorem polar_height_eq_zero {x y : Vec} (hy : hessian x *ᵥ y = 0) :
    polar x ones y = 0 := by
  rw [polar_exchange_outer x ones y, polar_exchange_last y ones x,
    polar_exchange_outer y x ones]
  simp [polar, hy]

private def combination {n : ℕ} (v : Fin n → Vec) : (Fin n → ℝ) →ₗ[ℝ] Vec :=
  Matrix.mulVecLin (fun i j => v j i)

private theorem combination_two (p q : Vec) (a : Fin 2 → ℝ) :
    combination ![p,q] a = a 0 • p + a 1 • q := by
  ext i
  change (∑ j : Fin 2, (![p,q] : Fin 2 → Vec) j i * a j) = _
  simp [Fin.sum_univ_two, mul_comm]

private theorem combination_three (x p q : Vec) (a : Fin 3 → ℝ) :
    combination ![x,p,q] a = a 0 • x + (a 1 • p + a 2 • q) := by
  ext i
  change (∑ j : Fin 3, (![x,p,q] : Fin 3 → Vec) j i * a j) = _
  simp [Fin.sum_univ_three, mul_comm, add_assoc]

/-- A positive Gram determinant on a Hessian kernel pair forces its first height entry negative
when the base point has positive height. -/
theorem first_gram_entry_neg (x p q : Vec) (hx : 0 < quadratic x)
    (hp : hessian x *ᵥ p = 0) (hq : hessian x *ᵥ q = 0)
    (hdet : 0 < quadratic p * quadratic q - (polar p ones q)^2) : quadratic p < 0 := by
  by_contra hn
  have hnonzero : quadratic p ≠ 0 := by
    intro he
    rw [he, zero_mul] at hdet
    nlinarith only [sq_nonneg (polar p ones q), hdet]
  have hfirst : 0 < quadratic p := lt_of_le_of_ne (le_of_not_gt hn) hnonzero.symm
  have hpos (a : Fin 3 → ℝ) (ha : a ≠ 0) : 0 < quadratic (combination ![x,p,q] a) := by
    let w := a 1 • p + a 2 • q
    have hw : hessian x *ᵥ w = 0 := by
      simp [w, mulVec_add, mulVec_smul, hp, hq]
    have hvalue : quadratic (a 0 • x + w) = (a 0)^2 * quadratic x + quadratic w := by
      simpa [polar_height_eq_zero hw] using quadratic_pair x w (a 0) 1
    rw [combination_three]
    change 0 < quadratic (a 0 • x + w)
    rw [hvalue]
    by_cases hzero : a 1 = 0 ∧ a 2 = 0
    · have ha₀ : a 0 ≠ 0 := by
        intro hz
        apply ha
        funext i
        fin_cases i
        · exact hz
        · exact hzero.1
        · exact hzero.2
      simpa [w, hzero.1, hzero.2, quadratic, polar] using
        mul_pos (sq_pos_of_ne_zero ha₀) hx
    · have hwpos : 0 < quadratic w :=
        pos_of_mul_pos_right (gram_product_pos p q hnonzero hdet (not_and_or.mp hzero)) hfirst.le
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) hx.le) hwpos
  have hdim := finrank_le_two_of_positive_map (combination ![x,p,q]) hpos
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
  omega

/-- The real vector space annihilated by the Hessian at a matching score. -/
noncomputable def hessianKernel (x : Vec) : Submodule ℝ Vec :=
  LinearMap.ker (hessian x).mulVecLin

/-- Positive height and a positive Gram determinant certify negative definiteness on a kernel
of dimension at most two. -/
theorem kernel_quadratic_neg_of_gram (x p q : Vec) (hx : 0 < quadratic x)
    (hp : hessian x *ᵥ p = 0) (hq : hessian x *ᵥ q = 0)
    (hdim : Module.finrank ℝ (hessianKernel x) ≤ 2)
    (hdet : 0 < quadratic p * quadratic q - (polar p ones q)^2)
    (y : Vec) (hy : hessian x *ᵥ y = 0) (hne : y ≠ 0) : quadratic y < 0 := by
  have hpneg := first_gram_entry_neg x p q hx hp hq hdet
  have hneg (a : Fin 2 → ℝ) (ha : a ≠ 0) : quadratic (combination ![p,q] a) < 0 := by
    have hab : a 0 ≠ 0 ∨ a 1 ≠ 0 := by
      by_contra hh
      obtain ⟨ha₀, ha₁⟩ := not_or.mp hh
      apply ha
      ext i
      fin_cases i
      · exact not_not.mp ha₀
      · exact not_not.mp ha₁
    rw [combination_two]
    have hh := gram_product_pos p q hpneg.ne hdet hab
    exact neg_of_mul_pos_right hh hpneg.le
  let L := combination ![p,q]
  have hinj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro a ha
    by_contra haz
    have hn := hneg a haz
    change L a = 0 at ha
    change quadratic (L a) < 0 at hn
    simp [ha, quadratic, polar] at hn
  have hle : LinearMap.range L ≤ hessianKernel x := by
    rintro z ⟨a,rfl⟩
    change hessian x *ᵥ combination ![p,q] a = 0
    rw [combination_two]
    simp [mulVec_add, mulVec_smul, hp, hq]
  have hrank : Module.finrank ℝ (LinearMap.range L) = 2 := by
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
      LinearMap.finrank_range_of_inj hinj
  have heq : LinearMap.range L = hessianKernel x :=
    Submodule.eq_of_le_of_finrank_le hle (by simpa only [hrank] using hdim)
  have hmember : y ∈ LinearMap.range L := by
    rw [heq]
    exact hy
  obtain ⟨a,rfl⟩ := hmember
  exact hneg a (fun ha => hne (by simp only [ha, LinearMap.map_zero]))

/-- The same height Gram test excludes any complex solution of the matching quadrics. -/
theorem no_matching_lift_of_gram (x p q : Vec) (hx : 0 < quadratic x)
    (hp : hessian x *ᵥ p = 0) (hq : hessian x *ᵥ q = 0)
    (hdim : Module.finrank ℝ (hessianKernel x) ≤ 2)
    (hdet : 0 < quadratic p * quadratic q - (polar p ones q)^2) :
    ¬ ∃ z : Fin 14 → ℂ, (fun i => (z i).re) = x ∧ hessian z *ᵥ z = 0 := by
  rintro ⟨z, hreal, hz⟩
  let y := fun i => (z i).im
  have he := real_imag_quadrics z hz
  change (hessian (fun i => (z i).re) *ᵥ y = 0) ∧
    hessian (fun i => (z i).re) *ᵥ (fun i => (z i).re) = hessian y *ᵥ y at he
  rw [hreal] at he
  have hvalue : quadratic x = quadratic y := polar_eq_of_quadrics x y he.2 ones
  have hy : 0 < quadratic y := hvalue ▸ hx
  have hne : y ≠ 0 := by
    intro hzero
    simp [hzero, quadratic, polar] at hy
  exact hy.not_gt (kernel_quadratic_neg_of_gram x p q hx hp hq hdim hdet y he.1 hne)

/-- Apply the height Gram test to permutation products of a rank-at-most-two matrix. -/
theorem no_rank_two_of_gram (x p q : Vec) (hx : 0 < quadratic x)
    (hp : hessian x *ᵥ p = 0) (hq : hessian x *ᵥ q = 0)
    (hdim : Module.finrank ℝ (hessianKernel x) ≤ 2)
    (hdet : 0 < quadratic p * quadratic q - (polar p ones q)^2)
    (M : Matrix (Fin 4) (Fin 4) ℂ) (hM : M.rank ≤ 2) :
    (fun i => (coordinates M i).re) ≠ x := by
  intro hreal
  exact no_matching_lift_of_gram x p q hx hp hq hdim hdet
    ⟨coordinates M, hreal, hessian_coordinates_of_rank_le_two M hM⟩

end OMA.MDO4.HeightPositiveIndex
