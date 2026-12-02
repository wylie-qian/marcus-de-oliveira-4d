import MDO4.CayleyMinor
import MDO4.RealRational

/-! An inverse-free form of the remaining support inequality. At order four
the determinant of every column replacement has degree four in the Cayley
parameters. Its square gives the same denominator for every block mass. -/

namespace OMA.MDO4.CayleySupport

open scoped BigOperators Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

private noncomputable def columnOrder (I J : Finset n) (h : I.card = J.card) (j : n) : n :=
  if hj : j ∈ I then ((Fintype.equivOfCardEq (by simpa using h) : I ≃ J) ⟨j, hj⟩ : n) else j

noncomputable def squaredMinorNumerator (C B : Matrix n n ℝ) (I J : Finset n) : ℝ :=
  if h : I.card = J.card then (replaceColumns C B I (columnOrder I J h)).det ^ 2 else 0

theorem squaredMinorNumerator_eq (C : Matrix n n ℝ) (O : Matrix.orthogonalGroup n ℝ)
    (I J : Finset n) : squaredMinorNumerator C (C * O.val) I J =
      C.det ^ 2 * blockMass (weight (complexOrthogonal O)) I J := by
  classical
  by_cases h : I.card = J.card
  · let e : I ≃ J := Fintype.equivOfCardEq (by simpa using h)
    let M := O.val.submatrix (fun i : I => (i : n)) (fun j : I => (e j : n))
    have he (j : I) : columnOrder I J h j = e j := by simp [columnOrder, e, j.property]
    have hm : blockMass (weight (complexOrthogonal O)) I J = M.det ^ 2 := by
      have hx := blockMarginal_eq_normSq_det (complexOrthogonal O) I J (Equiv.refl I) e
      change _ = Complex.normSq (M.map Complex.ofReal).det at hx
      have hd : (M.map Complex.ofReal).det = (M.det : ℂ) := (RingHom.map_det Complex.ofRealHom M).symm
      rw [hd, Complex.normSq_ofReal] at hx
      simpa only [blockMass, sq] using hx
    simp only [squaredMinorNumerator, dif_pos h, det_replaceColumns_mul, mul_pow, he, hm, M]
  · simp [squaredMinorNumerator, h, blockMass_zero_of_card_ne _ I J h]

private noncomputable def moment (C B : Matrix n n ℝ) (I : Finset n) (c : n → ℂ) : ℂ :=
  ∑ J : Finset n, squaredMinorNumerator C B I J • (∏ b ∈ J, c b)

private theorem moment_eq (C : Matrix n n ℝ) (O : Matrix.orthogonalGroup n ℝ)
    (I : Finset n) (c : n → ℂ) : moment C (C * O.val) I c =
      C.det ^ 2 • ∑ σ, weight (complexOrthogonal O) σ • (∏ a ∈ I, c (σ a)) := by
  simp only [moment, squaredMinorNumerator_eq, mul_smul, ← Finset.smul_sum, regroup_monomial]

/-- The four spectral monomials in the normalized lift, with the common
denominator cleared before the support functional is applied. -/
noncomputable def clearedLift (C B : Matrix n n ℝ) (i j l : n) (c : n → ℂ) : ℂ × ℂ :=
  (moment C B {i} c + moment C B {i,j} c, moment C B {i,l} c + moment C B {i,j,l} c)

theorem clearedLift_eq (C : Matrix n n ℝ) (O : Matrix.orthogonalGroup n ℝ) (i j l : n)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (c : n → ℂ) :
    clearedLift C (C * O.val) i j l c =
    C.det ^ 2 • ∑ σ, weight (complexOrthogonal O) σ • DenseNodes.liftedVertex i j l c σ := by
  apply Prod.ext
  · simp [clearedLift, moment_eq, DenseNodes.liftedVertex, Prod.fst_sum, hij,
      mul_add, smul_add, Finset.sum_add_distrib]
  · simp [clearedLift, moment_eq, DenseNodes.liftedVertex, Prod.snd_sum, hij, hil, hjl,
      mul_add, add_mul, mul_assoc, smul_add, Finset.sum_add_distrib]

noncomputable def gapAt (C B : Matrix n n ℝ) (i j l : n) (c : n → ℂ)
    (f : (ℂ × ℂ) →ₗ[ℝ] ℝ) (s : Equiv.Perm n) : ℝ :=
  C.det ^ 2 * f (DenseNodes.liftedVertex i j l c s) - f (clearedLift C B i j l c)

/-- All terms of the cleared four-dimensional gap scale by the eighth power. -/
theorem gapAt_scale (hn : Fintype.card n = 4) (t : ℝ) (C B : Matrix n n ℝ) (i j l : n)
    (c : n → ℂ) (f : (ℂ × ℂ) →ₗ[ℝ] ℝ) (s : Equiv.Perm n) :
    gapAt (t • C) (t • B) i j l c f s = t ^ 8 * gapAt C B i j l c f s := by
  have hd (M : Matrix n n ℝ) : (t • M).det ^ 2 = t ^ 8 * M.det ^ 2 := by
    rw [Matrix.det_smul, hn, mul_pow]
    ring
  have hm (I J : Finset n) : squaredMinorNumerator (t • C) (t • B) I J =
      t ^ 8 * squaredMinorNumerator C B I J := by
    by_cases h : I.card = J.card
    · have hr (k : n → n) : replaceColumns (t • C) (t • B) I k = t • replaceColumns C B I k := by
        ext a b
        by_cases hb : b ∈ I <;> simp [replaceColumns, hb]
      simp only [squaredMinorNumerator, dif_pos h, hr, hd]
    · simp [squaredMinorNumerator, h]
  have hM (I : Finset n) : moment (t • C) (t • B) I c = t ^ 8 • moment C B I c := by
    simp only [moment, hm, mul_smul, Finset.smul_sum]
  have hL : clearedLift (t • C) (t • B) i j l c = t ^ 8 • clearedLift C B i j l c := by
    ext <;> simp [clearedLift, hM, smul_add]
  simp only [gapAt, hL, hd, map_smul, smul_eq_mul]
  ring

theorem hasSupport_iff_cleared_gap (C : Matrix n n ℝ) (O : Matrix.orthogonalGroup n ℝ)
    (hC : C.det ≠ 0) (i j l : n) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (c : n → ℂ) (f : (ℂ × ℂ) →ₗ[ℝ] ℝ) :
    DenseNodes.HasSupport (weight (complexOrthogonal O)) i j l c f ↔
      ∃ s, 0 ≤ gapAt C (C * O.val) i j l c f s := by
  simp only [gapAt, clearedLift_eq C O i j l hij hil hjl, map_smul, smul_eq_mul, map_sum,
    sub_nonneg, mul_le_mul_iff_right₀ (sq_pos_of_ne_zero hC), DenseNodes.HasSupport]

/-- Exact H2 with no orthogonal matrix, inverse, or unitary constraints left
in the universal test. For fixed spectral data and supporting permutation the
gap is a homogeneous octic in the entries of the two real matrix pencils. -/
theorem remaining_H2_iff_octic_support :
    R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1.H2 ↔
    ∀ (n : Type) [Fintype n] [DecidableEq n], Fintype.card n = 4 →
      ∀ (d : ℕ) (A : Matrix n n ℤ) (i j l : n), i ≠ j → i ≠ l → j ≠ l →
        ∀ q : n → ℚ × ℚ, Function.Injective q → ∀ a : Fin 4 → ℚ,
          let S : Matrix n n ℝ := fun x y => ((A x y - A y x : ℤ) : ℝ)
          let D : Matrix n n ℝ := ((d + 1 : ℕ) : ℝ) • (1 : Matrix n n ℝ)
          ∃ s, 0 ≤ gapAt (D + S) (D - S) i j l (DenseNodes.gaussianNodes q)
            (DenseNodes.coordinateFunctional fun k => a k) s := by
  rw [RealRational.remaining_H2_iff_real_integer_cayley_support]
  apply forall_congr'; intro n
  apply forall_congr'; intro _
  apply forall_congr'; intro _
  apply forall_congr'; intro hn
  apply forall_congr'; intro d
  apply forall_congr'; intro A
  apply forall_congr'; intro i
  apply forall_congr'; intro j
  apply forall_congr'; intro l
  apply forall_congr'; intro hij
  apply forall_congr'; intro hil
  apply forall_congr'; intro hjl
  apply forall_congr'; intro q
  apply forall_congr'; intro hq
  apply forall_congr'; intro a
  obtain ⟨hdet, hm⟩ := RealRational.integer_cayley_pencils d A
  simpa only [hm] using hasSupport_iff_cleared_gap _ (RealRational.integerCayley d A)
    hdet i j l hij hil hjl (DenseNodes.gaussianNodes q) (DenseNodes.coordinateFunctional fun k => a k)

end OMA.MDO4.CayleySupport
