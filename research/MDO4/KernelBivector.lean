import MDO4.SimpleRootKernelPlane
import MDO4.KernelPencilSign

/-! A nonzero entry of a skew matrix of kernel rows gives a chart for a kernel plane. -/
namespace OMA.MDO4.KernelBivector

open scoped Matrix
open Matrix SpectralCubic
open SpectralMatching (hessian)

/-- The two rows through a nonzero skew entry are independent. -/
theorem linearIndependent_rows_of_pivot {F ι : Type*} [Field F]
    (W : Matrix ι ι F) (hdiag : ∀ i, W i i = 0) (hskew : ∀ i j, W i j = -W j i)
    {i j : ι} (hij : W i j ≠ 0) :
    LinearIndependent F (![W i, W j] : Fin 2 → ι → F) := by
  rw [linearIndependent_fin2]
  change W j ≠ 0 ∧ ∀ a : F, a • W j ≠ W i
  have hji : W j i ≠ 0 := by
    rw [hskew j i, neg_ne_zero]
    exact hij
  constructor
  · intro h
    exact hji (congrFun h i)
  · intro a h
    apply hij
    simpa only [Pi.smul_apply, smul_eq_mul, hdiag, mul_zero] using (congrFun h j).symm

/-- Two such rows parametrize the whole kernel when its dimension is at most two. -/
theorem kernel_span_of_pivot {F ι κ : Type*} [Field F] [Fintype ι]
    (A : Matrix κ ι F) (W : Matrix ι ι F)
    (hnull : Module.finrank F (LinearMap.ker A.mulVecLin) ≤ 2)
    (hdiag : ∀ i, W i i = 0) (hskew : ∀ i j, W i j = -W j i)
    (hrows : ∀ i, A *ᵥ W i = 0) {i j : ι} (hij : W i j ≠ 0) :
    ∀ y : ι → F, A *ᵥ y = 0 → ∃ s t : F, y = s • W i + t • W j :=
  SimpleRootKernelPlane.kernel_span_of_nullity_le_two A hnull _ _ (hrows i) (hrows j)
    (linearIndependent_rows_of_pivot W hdiag hskew hij)

/-- A nonzero skew matrix of kernel rows supplies at least one kernel chart. -/
theorem exists_kernel_chart {F ι κ : Type*} [Field F] [Fintype ι]
    (A : Matrix κ ι F) (W : Matrix ι ι F)
    (hnull : Module.finrank F (LinearMap.ker A.mulVecLin) ≤ 2)
    (hdiag : ∀ i, W i i = 0) (hskew : ∀ i j, W i j = -W j i)
    (hrows : ∀ i, A *ᵥ W i = 0) (hW : W ≠ 0) :
    ∃ i j, W i j ≠ 0 ∧ ∀ y : ι → F, A *ᵥ y = 0 → ∃ s t : F, y = s • W i + t • W j := by
  have hentry : ∃ i j, W i j ≠ 0 := by
    by_contra! h
    exact hW (Matrix.ext h)
  obtain ⟨i, j, hij⟩ := hentry
  exact ⟨i, j, hij, kernel_span_of_pivot A W hnull hdiag hskew hrows hij⟩

/-- The Gram determinant of the fixed matching quadratic on two vectors. -/
def gramDet {R : Type*} [CommRing R] (p q : Fin 14 → R) : R :=
  quadratic p * quadratic q - (polar p ones q)^2

theorem gramDet_linearCombination {R : Type*} [CommRing R] (p q : Fin 14 → R) (a b c d : R) :
    gramDet (a • p + b • q) (c • p + d • q) = (a*d - b*c)^2 * gramDet p q := by
  have hsym := polar_exchange_outer q (ones : Fin 14 → R) p
  unfold gramDet quadratic
  simp only [polar, add_dotProduct, smul_dotProduct, mulVec_add, mulVec_smul,
    dotProduct_add, dotProduct_smul, smul_eq_mul] at hsym ⊢
  rw [hsym]
  ring

/-- The Gram determinant divided by the squared pivot is the same in every chart.
The denominator-free equation also applies when the second pair has zero pivot. -/
theorem gramDet_pivot_identity {F κ : Type*} [Field F]
    (A : Matrix κ (Fin 14) F) (W : Matrix (Fin 14) (Fin 14) F)
    (hnull : Module.finrank F (LinearMap.ker A.mulVecLin) ≤ 2)
    (hdiag : ∀ i, W i i = 0) (hskew : ∀ i j, W i j = -W j i)
    (hrows : ∀ i, A *ᵥ W i = 0) {i j : Fin 14} (hij : W i j ≠ 0) (k l : Fin 14) :
    W i j ^ 2 * gramDet (W k) (W l) = W k l ^ 2 * gramDet (W i) (W j) := by
  have hspan := kernel_span_of_pivot A W hnull hdiag hskew hrows hij
  obtain ⟨a, b, hk⟩ := hspan (W k) (hrows k)
  obtain ⟨c, d, hl⟩ := hspan (W l) (hrows l)
  have hli : W l i = d * W j i := by
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hdiag, mul_zero, zero_add]
      using congrFun hl i
  have hlj : W l j = c * W i j := by
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hdiag, mul_zero, add_zero]
      using congrFun hl j
  have hil : W i l = d * W i j := by
    rw [hskew i l, hli, hskew j i]
    ring
  have hjl : W j l = -(c * W i j) := by rw [hskew j l, hlj]
  have hkl : W k l = (a*d - b*c) * W i j := calc
    W k l = a * W i l + b * W j l := congrFun hk l
    _ = _ := by rw [hil, hjl]; ring
  rw [hkl, hk, hl, gramDet_linearCombination]
  ring

/-- A nonzero pivot, a negative first oriented value and a nonnegative Gram
determinant exclude a rank-at-most-two matching lift. -/
theorem no_rank_two_of_gram (x : Fin 14 → ℝ) (W : Matrix (Fin 14) (Fin 14) ℝ) (ε : ℝ)
    (hnull : Module.finrank ℝ (LinearMap.ker (hessian x).mulVecLin) ≤ 2)
    (hdiag : ∀ i, W i i = 0) (hskew : ∀ i j, W i j = -W j i)
    (hrows : ∀ i, hessian x *ᵥ W i = 0) {i j : Fin 14} (hij : W i j ≠ 0)
    (hx : 0 < ε * quadratic x) (hfirst : ε * quadratic (W i) < 0)
    (hG : 0 ≤ gramDet (W i) (W j))
    (M : Matrix (Fin 4) (Fin 4) ℂ) (hM : M.rank ≤ 2) :
    (fun k => (coordinates M k).re) ≠ x :=
  CommonImaginaryQuadrics.no_rank_two_of_quadratic_sign x ε hx
    (CommonImaginaryQuadrics.quadratic_kernel_nonpos_of_gram x (W i) (W j) ε
      (kernel_span_of_pivot (hessian x) W hnull hdiag hskew hrows hij) hfirst hG) M hM

/-- The determinant-pencil criterion on the two rows through a nonzero pivot. -/
theorem no_rank_two_of_pencil (x : Fin 14 → ℝ) (W : Matrix (Fin 14) (Fin 14) ℝ) (ε : ℝ)
    (hnull : Module.finrank ℝ (LinearMap.ker (hessian x).mulVecLin) ≤ 2)
    (hdiag : ∀ i, W i i = 0) (hskew : ∀ i j, W i j = -W j i)
    (hrows : ∀ i, hessian x *ᵥ W i = 0) {i j : Fin 14} (hij : W i j ≠ 0)
    (hx : 0 < ε * quadratic x) {e f h : ℝ} (he : 0 < e) (hE : 0 < e*h - f^2)
    (hG : 0 ≤ gramDet (W i) (W j))
    (hmix : ε * (e*quadratic (W j) + h*quadratic (W i) - 2*f*polar (W i) ones (W j)) ≤ 0)
    (M : Matrix (Fin 4) (Fin 4) ℂ) (hM : M.rank ≤ 2) :
    (fun k => (coordinates M k).re) ≠ x :=
  KernelPencilSign.no_rank_two_of_kernel_pencil x (W i) (W j) ε hx
    (kernel_span_of_pivot (hessian x) W hnull hdiag hskew hrows hij) he hE hG hmix M hM

end OMA.MDO4.KernelBivector
