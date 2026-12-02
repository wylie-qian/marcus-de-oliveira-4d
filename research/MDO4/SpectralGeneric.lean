import MDO4.ProductCone
import MDO4.RankTwoSupport
import MDO4.SpectralCubic
import Mathlib.Topology.Algebra.Polynomial

/-! Density of rank-two products with nonzero constant Hessian quadratic. -/

namespace OMA.MDO4.SpectralGeneric

open Matrix Polynomial Set
open scoped Matrix Polynomial Topology
open SpectralCubic (coordinates products quadratic quadratic_re_eq_det_normSq)

abbrev Mat := Matrix (Fin 4) (Fin 4) ℂ

private def witnessLeft : Matrix (Fin 4) (Fin 2) ℂ :=
  !![1, 0; 0, 1; 1, 1; 1, Complex.I]

private def witnessNormSq : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, 1, 1; 0, 1, 1, 1; 1, 1, 4, 2; 1, 1, 2, 4]

set_option maxRecDepth 8000 in
private theorem witness_det : ((witnessLeft * witnessLeftᴴ).map Complex.normSq).det = 4 := by
  have hinteger : witnessNormSq.det = 4 := by decide +kernel
  have hmap : (witnessLeft * witnessLeftᴴ).map Complex.normSq =
      witnessNormSq.map (Int.castRingHom ℝ) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
    fin_cases i <;> fin_cases j <;>
      norm_num [witnessLeft, witnessNormSq, Complex.star_def,
        Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
  rw [hmap]
  change ((Int.castRingHom ℝ).mapMatrix witnessNormSq).det = 4
  rw [← RingHom.map_det, hinteger]
  norm_num

private noncomputable def linePolynomial {m n : Type*} (A B : Matrix m n ℂ) : Matrix m n ℂ[X] :=
  Matrix.of fun i j => C (A i j) + X * C (B i j - A i j)

private theorem eval_line_zero {m n : Type*} (A B : Matrix m n ℂ) :
    (linePolynomial A B).map (evalRingHom (0 : ℂ)) = A := by
  ext i j
  simp [linePolynomial]

private theorem eval_line_one {m n : Type*} (A B : Matrix m n ℂ) :
    (linePolynomial A B).map (evalRingHom (1 : ℂ)) = B := by
  ext i j
  simp [linePolynomial]

private noncomputable def normSqPolynomial (p : ℂ[X]) : ℂ[X] := p * p.map (starRingEnd ℂ)

private theorem eval_normSqPolynomial (p : ℂ[X]) (t : ℝ) :
    (normSqPolynomial p).eval (t : ℂ) = (Complex.normSq (p.eval (t : ℂ)) : ℂ) := by
  have h := eval_map_apply (p := p) (starRingEnd ℂ) (t : ℂ)
  rw [Complex.conj_ofReal] at h
  rw [normSqPolynomial, eval_mul, h, Complex.mul_conj]

/-- Every rank-at-most-two matrix is a limit of rank-at-most-two matrices
whose real product coordinates have nonzero quadratic. -/
theorem mem_closure_quadratic_ne_zero (A : Mat) (hA : A.rank ≤ 2) :
    A ∈ closure {B : Mat | B.rank ≤ 2 ∧ quadratic (fun i => (coordinates B i).re) ≠ 0} := by
  obtain ⟨L, R, rfl⟩ := RankTwoSupport.exists_two_factors A hA
  let Lp := linePolynomial L witnessLeft
  let Rp := linePolynomial R witnessLeftᴴ
  let Ap := Lp * Rp
  let path (t : ℝ) := (evalRingHom (t : ℂ)).mapMatrix Ap
  have hpath (t : ℝ) : path t =
      Lp.map (evalRingHom (t : ℂ)) * Rp.map (evalRingHom (t : ℂ)) :=
    Matrix.map_mul
  have h0 : path 0 = L * R := by
    simp only [hpath, Complex.ofReal_zero, Lp, Rp, eval_line_zero]
  have h1 : path 1 = witnessLeft * witnessLeftᴴ := by
    simp only [hpath, Complex.ofReal_one, Lp, Rp, eval_line_one]
  let p := (Ap.map normSqPolynomial).det
  have hp (t : ℝ) : p.eval (t : ℂ) = (((path t).map Complex.normSq).det : ℂ) := by
    change (evalRingHom (t : ℂ)) (Ap.map normSqPolynomial).det = _
    rw [RingHom.map_det]
    change _ = Complex.ofRealHom (((path t).map Complex.normSq).det)
    rw [RingHom.map_det]
    congr 1
    ext i j
    exact eval_normSqPolynomial _ t
  have hpne : p ≠ 0 := by
    intro h
    have he := hp 1
    rw [h, eval_zero, h1, witness_det] at he
    norm_num at he
  let E : Set ℝ := {t | p.IsRoot (t : ℂ)}
  have hE : E.Finite :=
    (finite_setOfPred_isRoot hpne).preimage Complex.ofReal_injective.injOn
  have h_dense : Dense Eᶜ := hE.countable.dense_compl ℝ
  have h_cont : Continuous path := continuous_matrix fun i j =>
    (Ap i j).continuous.comp Complex.continuous_ofReal
  rw [← h0]
  refine closure_mono ?_ (mem_closure_image h_cont.continuousAt (h_dense 0))
  rintro _ ⟨t, ht, rfl⟩
  have hr : (path t).rank ≤ 2 := by
    rw [hpath]
    exact (rank_mul_le_left _ _).trans (by simpa using (Lp.map (evalRingHom (t : ℂ))).rank_le_width)
  refine ⟨hr, fun hz => ht ?_⟩
  change p.eval (t : ℂ) = 0
  rw [hp, ← quadratic_re_eq_det_normSq _ hr, hz]
  simp

/-- The closure of the nonzero-quadratic locus is the full rank-at-most-two locus. -/
theorem closure_quadratic_ne_zero :
    closure {B : Mat | B.rank ≤ 2 ∧ quadratic (fun i => (coordinates B i).re) ≠ 0} =
      {A : Mat | A.rank ≤ 2} :=
  subset_antisymm
    (closure_minimal (fun _ h => h.1) ProductCone.isClosed_rank_le_two)
    (fun A hA => mem_closure_quadratic_ne_zero A hA)

/-- A continuous identity verified on the nonzero-quadratic locus
holds on the whole rank-at-most-two locus. -/
theorem eq_of_quadratic_ne_zero {T : Type*} [TopologicalSpace T] [T2Space T]
    {F G : Mat → T} (hF : ContinuousOn F {A | A.rank ≤ 2}) (hG : ContinuousOn G {A | A.rank ≤ 2})
    (h : ∀ B : Mat, B.rank ≤ 2 → quadratic (fun i => (coordinates B i).re) ≠ 0 → F B = G B)
    (A : Mat) (hA : A.rank ≤ 2) : F A = G A := by
  have heq : EqOn F G {B : Mat | B.rank ≤ 2 ∧ quadratic (fun i => (coordinates B i).re) ≠ 0} :=
    fun B hB => h B hB.1 hB.2
  exact heq.of_subset_closure hF hG (fun _ hB => hB.1)
    (fun B hB => mem_closure_quadratic_ne_zero B hB) hA

/-- Real parts of the twenty-four products, in the same order as `SpectralCubic.products`. -/
def realProducts (A : Mat) : Fin 24 → ℝ := fun p => (products A p).re

theorem continuous_realProducts : Continuous realProducts := by
  apply continuous_pi
  intro p
  apply Complex.continuous_re.comp
  exact continuous_finsetProd _ fun i _ => continuous_apply_apply i (RelaxedOrders.permutation p i)

/-- The largest real product height. -/
noncomputable def maxHeight (A : Mat) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (realProducts A)

theorem continuous_maxHeight : Continuous maxHeight :=
  Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ =>
    (continuous_apply i).comp continuous_realProducts

/-- A spectral identity with a continuous height parameter extends to every
rank-at-most-two spectrum. The height can be the maximum or an arbitrary constant. -/
theorem spectral_eq_of_quadratic_ne_zero {T : Type*} [TopologicalSpace T] [T2Space T]
    {F G : (Fin 24 → ℝ) × ℝ → T} (hF : Continuous F) (hG : Continuous G)
    {M : Mat → ℝ} (hM : Continuous M)
    (h : ∀ A : Mat, A.rank ≤ 2 → quadratic (fun i => (coordinates A i).re) ≠ 0 →
      F (realProducts A, M A) = G (realProducts A, M A))
    (A : Mat) (hA : A.rank ≤ 2) : F (realProducts A, M A) = G (realProducts A, M A) := by
  have hpair := continuous_realProducts.prodMk hM
  exact eq_of_quadratic_ne_zero (hF.comp hpair).continuousOn (hG.comp hpair).continuousOn h A hA

end OMA.MDO4.SpectralGeneric
