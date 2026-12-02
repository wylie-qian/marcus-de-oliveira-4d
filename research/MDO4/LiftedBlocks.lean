import MDO4.DenseNodes
import MDO4.PairMarginal
import MDO4.PhaseMinor

/-! Transfer of all lifted support inequalities through a common mixture of minor masses. -/

namespace OMA.MDO4

open scoped BigOperators

variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def blockMass (w : Equiv.Perm n → ℝ) (I J : Finset n) : ℝ :=
  ∑ σ : Equiv.Perm n, if I.image σ = J then w σ else 0

/-- Left and right diagonal changes of phase preserve each individual real weight. -/
theorem weight_eq_of_phase_gauge (U V : unitary (Matrix n n ℂ)) (p q : n → ℂ)
    (hp : ∀ i, Complex.normSq (p i) = 1) (hq : ∀ j, Complex.normSq (q j) = 1)
    (hV : ∀ i j, V.val i j = p i * U.val i j * q j) (σ : Equiv.Perm n) :
    weight V σ = weight U σ := by
  classical
  let d := (∏ i, p i) * ∏ j, q j
  have hd : d * star d = 1 := by
    rw [Complex.star_def, Complex.mul_conj]
    simp [d, Complex.normSq_mul, map_prod, hp, hq]
  have hmatrix : V.val = Matrix.diagonal p * U.val * Matrix.diagonal q := by
    ext i j
    simpa using hV i j
  have hdet : V.val.det = d * U.val.det := by
    rw [hmatrix, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
    dsimp [d]
    ring
  have hprod : (∏ i, V.val i (σ i)) = d * ∏ i, U.val i (σ i) := by
    have hqperm : (∏ i, q (σ i)) = ∏ i, q i := Equiv.prod_comp σ q
    simp only [hV, Finset.prod_mul_distrib, hqperm]
    dsimp [d]
    ring
  simp only [weight, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, hdet, hprod, star_mul]
  congr 1
  linear_combination (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, U.val i (σ i)) * star U.val.det) * hd

theorem blockMass_zero_of_card_ne (w : Equiv.Perm n → ℝ) (I J : Finset n)
    (h : I.card ≠ J.card) : blockMass w I J = 0 := by
  apply Finset.sum_eq_zero
  intro σ _
  have he : I.image σ ≠ J := by
    intro h'
    exact h ((Finset.card_image_of_injective I σ.injective).symm.trans (congrArg Finset.card h'))
  simp [he]

/-- Common endpoint weights for every minor of a phased real rank-one pencil. -/
theorem blockMass_of_phase_pencil (U posU negU : unitary (Matrix n n ℂ))
    (A : Matrix n n ℝ) (u v : n → ℝ) (z : ℂ) (hz : Complex.normSq z = 1)
    (hU : ∀ i j, U.val i j = (A i j : ℂ) + z * ((u i : ℂ) * (v j : ℂ)))
    (hp : ∀ i j, posU.val i j = ((A i j + u i * v j : ℝ) : ℂ))
    (hm : ∀ i j, negU.val i j = ((A i j - u i * v j : ℝ) : ℂ))
    (I J : Finset n) :
    blockMass (weight U) I J = (1 + z.re) / 2 * blockMass (weight posU) I J +
      (1 - z.re) / 2 * blockMass (weight negU) I J := by
  classical
  by_cases he : I.card = J.card
  · let e : I ≃ J := Fintype.equivOfCardEq (by simpa using he)
    let r (k : I) : n := k
    let c (k : I) : n := e k
    let N := A.submatrix r c
    let p := u ∘ r
    let q := v ∘ c
    have h1 : U.val.submatrix r c = N.map Complex.ofReal +
        z • Matrix.vecMulVec (fun i => (p i : ℂ)) (fun j => (q j : ℂ)) := by
      ext i j
      exact hU _ _
    have h2 : posU.val.submatrix r c = (N + Matrix.vecMulVec p q).map Complex.ofReal := by
      ext i j
      exact hp _ _
    have h3 : negU.val.submatrix r c = (N - Matrix.vecMulVec p q).map Complex.ofReal := by
      ext i j
      exact hm _ _
    have hdet (B : Matrix I I ℝ) : Complex.normSq (B.map Complex.ofReal).det = B.det ^ 2 := by
      rw [show (B.map Complex.ofReal).det = (B.det : ℂ) from (RingHom.map_det Complex.ofRealHom B).symm]
      simp [sq]
    have hx (V : unitary (Matrix n n ℂ)) :
        blockMass (weight V) I J = Complex.normSq (V.val.submatrix r c).det :=
      blockMarginal_eq_normSq_det V I J (Equiv.refl I) e
    rw [hx, hx, hx, h1, h2, h3, hdet, hdet]
    exact normSq_det_rankOne_phase N p q z hz
  · simp [blockMass_zero_of_card_ne _ I J he]

theorem regroup_monomial (w : Equiv.Perm n → ℝ) (I : Finset n) (c : n → ℂ) :
    (∑ σ, w σ • (∏ a ∈ I, c (σ a))) =
      ∑ J : Finset n, blockMass w I J • (∏ b ∈ J, c b) := by
  simp only [blockMass, Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  simp [ite_smul, Finset.prod_image σ.injective.injOn]

/-- Block masses determine the whole lifted mean, before applying the support functional. -/
theorem mean_liftedVertex_congr (w w' : Equiv.Perm n → ℝ)
    (h : ∀ I J, blockMass w I J = blockMass w' I J) (i j l : n)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (c : n → ℂ) :
    (∑ σ, w σ • DenseNodes.liftedVertex i j l c σ) =
      ∑ σ, w' σ • DenseNodes.liftedVertex i j l c σ := by
  let m (I : Finset n) (σ : Equiv.Perm n) := ∏ a ∈ I, c (σ a)
  have mono (I : Finset n) : (∑ σ, w σ • m I σ) = ∑ σ, w' σ • m I σ := by
    simp only [m, regroup_monomial, h]
  have hf (σ : Equiv.Perm n) : (DenseNodes.liftedVertex i j l c σ).1 = m {i} σ + m {i,j} σ := by
    simp [DenseNodes.liftedVertex, m, hij, mul_add]
  have hs (σ : Equiv.Perm n) : (DenseNodes.liftedVertex i j l c σ).2 = m {i,l} σ + m {i,j,l} σ := by
    simp [DenseNodes.liftedVertex, m, hij, hil, hjl, add_mul, mul_add, mul_assoc]
  apply Prod.ext
  · simp only [Prod.fst_sum, Prod.smul_fst, hf, smul_add, Finset.sum_add_distrib, mono]
  · simp only [Prod.snd_sum, Prod.smul_snd, hs, smul_add, Finset.sum_add_distrib, mono]

/-- Support passes from both endpoint matrices to their common mixture of block masses. -/
theorem hasSupport_of_block_mixture (w p q : Equiv.Perm n → ℝ) (a b : ℝ) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1)
    (h : ∀ I J, blockMass w I J = a * blockMass p I J + b * blockMass q I J)
    (i j l : n) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (c : n → ℂ)
    (f : (ℂ × ℂ) →ₗ[ℝ] ℝ) (hp : DenseNodes.HasSupport p i j l c f)
    (hq : DenseNodes.HasSupport q i j l c f) : DenseNodes.HasSupport w i j l c f := by
  classical
  let m (σ : Equiv.Perm n) := a * p σ + b * q σ
  have hm (I J : Finset n) : blockMass w I J = blockMass m I J := by
    rw [h]
    simp only [blockMass, m, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro σ _
    split_ifs <;> simp
  let V := DenseNodes.liftedVertex i j l c
  let score := fun σ => f (V σ)
  have he := congrArg f (mean_liftedVertex_congr w m hm i j l hij hil hjl c)
  simp only [map_sum, map_smul, smul_eq_mul] at he
  obtain ⟨s, _, hs⟩ := Finset.univ.exists_max_image score Finset.univ_nonempty
  obtain ⟨t, ht⟩ := hp
  obtain ⟨u, hu⟩ := hq
  refine ⟨s, he.trans_le ?_⟩
  change (∑ σ, m σ * score σ) ≤ score s
  calc
    _ = a * (∑ σ, p σ * score σ) + b * (∑ σ, q σ * score σ) := by
      simp only [m, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ a * score s + b * score s := add_le_add
      (mul_le_mul_of_nonneg_left (ht.trans (hs t (Finset.mem_univ _))) ha)
      (mul_le_mul_of_nonneg_left (hu.trans (hs u (Finset.mem_univ _))) hb)
    _ = _ := by rw [← add_mul, hab, one_mul]

end OMA.MDO4
