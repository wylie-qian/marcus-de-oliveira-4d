import MDO4.SpectralTangent
import Mathlib.Algebra.Polynomial.Taylor

/-! A simple squared determinant root bounds the kernel of the height Hessian. -/
namespace OMA.MDO4.SimpleRootKernelPlane

open Matrix Polynomial SpectralCubic
open SpectralMatching (hessian)
open SpectralRootOrder (clearedHessian)
open SpectralTangent (heightScore)
open scoped Matrix Polynomial

/-- At a simple root of a squared factor, with the other factor nonzero,
the polynomial matrix has nullity at most two. -/
theorem card_le_rank_add_two_of_simple_det_square {F ι : Type*} [Field F]
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι F[X]) (q r : F[X]) (t : F)
    (hdet : A.det = q^2 * r) (hq : q.eval t = 0) (hs : q.derivative.eval t ≠ 0)
    (hr : r.eval t ≠ 0) :
    Fintype.card ι ≤ (A.map (evalRingHom t)).rank + 2 := by
  let T : F[X] →+* F[X] := (taylorAlgHom t).toRingHom
  let B := A.map T
  have hb : B.det = (taylor t q)^2 * taylor t r := by
    change (T.mapMatrix A).det = _
    rw [← RingHom.map_det, hdet, map_mul, map_pow]
    rfl
  have hev : B.map (evalRingHom 0) = A.map (evalRingHom t) := by
    ext i j
    change (taylor t (A i j)).eval 0 = (A i j).eval t
    rw [taylor_eval, zero_add]
  have hc : B.det.coeff 2 ≠ 0 := by
    rw [hb]
    exact SpectralRootOrder.quadratic_coefficient_of_simple_square _ _
      (by simpa using hq) (by simpa using hs) (by simpa using hr)
  rw [← hev]
  exact SpectralRootOrder.card_le_rank_add_of_det_coeff_ne_zero B 2 hc

/-- Two independent kernel columns span the kernel of any matrix of nullity at most two. -/
theorem kernel_span_of_nullity_le_two {F ι κ : Type*} [Field F] [Fintype ι]
    (A : Matrix κ ι F) (hnull : Module.finrank F (LinearMap.ker A.mulVecLin) ≤ 2)
    (p q : ι → F) (hp : A *ᵥ p = 0) (hq : A *ᵥ q = 0)
    (hind : LinearIndependent F (![p, q] : Fin 2 → ι → F)) :
    ∀ y : ι → F, A *ᵥ y = 0 → ∃ s t : F, y = s • p + t • q := by
  have hsub : Submodule.span F ({p, q} : Set (ι → F)) ≤ LinearMap.ker A.mulVecLin := by
    apply Submodule.span_le.mpr
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · exact hp
    · exact hq
  have hdim : Module.finrank F (Submodule.span F ({p, q} : Set (ι → F))) = 2 := by
    have hpair : Set.range (![p, q] : Fin 2 → ι → F) = {p, q} :=
      Matrix.range_cons_cons_empty p q ![]
    rw [← hpair, finrank_span_eq_card hind, Fintype.card_fin]
  have hspan := Submodule.eq_of_le_of_finrank_le hsub (by rw [hdim]; exact hnull)
  intro y hy
  have hm : y ∈ Submodule.span F ({p, q} : Set (ι → F)) := by
    rw [hspan]
    exact hy
  obtain ⟨s, t, h⟩ := Submodule.mem_span_pair.mp hm
  exact ⟨s, t, h.symm⟩

/-- A nonzero Gram determinant of the fixed matching quadratic implies independence. -/
theorem linearIndependent_of_quadratic_gram_ne_zero {F : Type*} [Field F]
    (p q : Fin 14 → F) (hG : quadratic p * quadratic q - (polar p ones q)^2 ≠ 0) :
    LinearIndependent F (![p, q] : Fin 2 → Fin 14 → F) := by
  rw [linearIndependent_fin2]
  change q ≠ 0 ∧ ∀ a : F, a • q ≠ p
  constructor
  · rintro rfl
    exact hG (by simp [quadratic, polar])
  · intro a ha
    apply hG
    rw [← ha]
    simp only [quadratic, polar, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring

/-- At a simple root of a section square, the height Hessian has nullity at most two. -/
theorem height_kernel_finrank_le_two (g : Fin 14 → ℝ[X]) (f : ℝ[X]) (t : ℝ)
    (he : SpectralEliminant.eliminant g = -(27 : ℝ[X]) * f^2)
    (hf : f.eval t = 0) (hs : f.derivative.eval t ≠ 0)
    (hK : quadratic (evalRingHom t ∘ g) ≠ 0) :
    Module.finrank ℝ (LinearMap.ker (hessian (heightScore (evalRingHom t ∘ g))).mulVecLin) ≤ 2 := by
  let A := hessian (heightScore (evalRingHom t ∘ g))
  let r : ℝ[X] := -(3 : ℝ[X])^14 * (quadratic g)^12
  have hk : evalRingHom t (quadratic g) ≠ 0 := by
    have ho : evalRingHom t ∘ (ones : Fin 14 → ℝ[X]) = ones := by ext i; simp [ones]
    simpa only [quadratic, SpectralEliminant.map_polar, ho] using hK
  have hr : r.eval t ≠ 0 := by
    change evalRingHom t r ≠ 0
    simp only [r, map_mul, map_neg, map_pow, map_ofNat]
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 14 (by norm_num))) (pow_ne_zero 12 hk)
  have hR := card_le_rank_add_two_of_simple_det_square (clearedHessian g) f r t
    (SpectralTangent.cleared_det_of_eliminant_square g f he) hf hs hr
  have hc : (3 * quadratic (evalRingHom t ∘ g)) ∈ nonZeroDivisors ℝ :=
    mem_nonZeroDivisors_iff_ne_zero.mpr (mul_ne_zero (by norm_num) hK)
  rw [SpectralRootOrder.eval_clearedHessian g t hK,
    Matrix.rank_smul_of_mem_nonZeroDivisors _ hc, Fintype.card_fin] at hR
  change 14 ≤ A.rank + 2 at hR
  change Module.finrank ℝ (LinearMap.ker A.mulVecLin) ≤ 2
  have hdim : A.rank + Module.finrank ℝ (LinearMap.ker A.mulVecLin) = 14 := by
    rw [Matrix.rank, LinearMap.finrank_range_add_finrank_ker, Module.finrank_pi, Fintype.card_fin]
  omega

/-- A certified independent pair on the height Hessian therefore parametrizes its whole kernel. -/
theorem height_kernel_span (g : Fin 14 → ℝ[X]) (f : ℝ[X]) (t : ℝ)
    (he : SpectralEliminant.eliminant g = -(27 : ℝ[X]) * f^2)
    (hf : f.eval t = 0) (hs : f.derivative.eval t ≠ 0)
    (hK : quadratic (evalRingHom t ∘ g) ≠ 0)
    (p q : Fin 14 → ℝ) (hp : hessian (heightScore (evalRingHom t ∘ g)) *ᵥ p = 0)
    (hq : hessian (heightScore (evalRingHom t ∘ g)) *ᵥ q = 0)
    (hind : LinearIndependent ℝ (![p, q] : Fin 2 → Fin 14 → ℝ)) :
    ∀ y : Fin 14 → ℝ, hessian (heightScore (evalRingHom t ∘ g)) *ᵥ y = 0 →
      ∃ s u : ℝ, y = s • p + u • q :=
  kernel_span_of_nullity_le_two _ (height_kernel_finrank_le_two g f t he hf hs hK) p q hp hq hind

end OMA.MDO4.SimpleRootKernelPlane
