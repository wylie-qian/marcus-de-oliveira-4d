import MDO4.BlockGapCoordinates
import MDO4.SpectralEliminant

/-! Triangular multiplication certificates for matching determinants. -/

namespace OMA.MDO4.MatchingDetCertificate

open scoped BigOperators Matrix
open Matrix SpectralMatching SpectralCubic

/-- The diagonal product of a square matrix. -/
def diagonalProduct {R ι : Type*} [CommMonoid R] [Fintype ι] (A : Matrix ι ι R) : R :=
  ∏ i, A i i

/-- A triangular product identity certifies a determinant over an integral domain. -/
theorem det_eq_of_triangular_product {R ι : Type*} [CommRing R] [IsDomain R]
    [LinearOrder ι] [Fintype ι] (A L U : Matrix ι ι R) (d : R)
    (hL : L.IsLowerTriangular) (hU : U.IsUpperTriangular) (h : L * A = U)
    (hL0 : diagonalProduct L ≠ 0) (hd : diagonalProduct U = diagonalProduct L * d) :
    A.det = d := by
  have hp := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_of_isLowerTriangular _ hL,
    Matrix.det_of_isUpperTriangular hU] at hp
  exact mul_left_cancel₀ hL0 (hp.trans hd)

/-- The same certificate with a signed row permutation before triangular elimination. -/
theorem det_eq_of_permuted_triangular_product {R ι : Type*} [CommRing R] [IsDomain R]
    [LinearOrder ι] [Fintype ι] (A L U : Matrix ι ι R) (σ : Equiv.Perm ι) (d : R)
    (hL : L.IsLowerTriangular) (hU : U.IsUpperTriangular)
    (h : L * A.submatrix σ id = U) (hL0 : diagonalProduct L ≠ 0)
    (hd : diagonalProduct U = diagonalProduct L * ((Equiv.Perm.sign σ : ℤ) * d)) :
    A.det = d := by
  have hp := det_eq_of_triangular_product (A.submatrix σ id) L U _ hL hU h hL0 hd
  rw [Matrix.det_permute] at hp
  have hsign : ((Equiv.Perm.sign σ : ℤ) : R) ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  exact mul_left_cancel₀ hsign hp

/-- The canonical exceptional ray on the fourteen matching coordinates. -/
def referenceGap {R : Type*} [Ring R] (i : Fin 14) : R :=
  BlockGapCoordinates.exceptionalInt (basisIndex i)

private abbrev IntMat := Matrix (Fin 14) (Fin 14) ℤ

private def rowOrder : Equiv.Perm (Fin 14) :=
  Equiv.swap 2 6 * Equiv.swap 3 5 * Equiv.swap 4 7 * Equiv.swap 8 9

private theorem rowOrder_sign : Equiv.Perm.sign rowOrder = 1 := by
  simp [rowOrder, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap', Fin.ext_iff]

private def lower : IntMat :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -1, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
    1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0;
    -2, -1, 1, 0, 1, -1, -2, 0, 1, 0, 0, 0, 0, 0;
    1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0;
    -1, -2, -1, 0, 0, -1, 0, -1, -1, -1, 1, 0, 0, 0;
    1, 0, -1, 0, -2, 1, 0, -3, -3, 1, 1, 2, 0, 0;
    1, 0, -1, 0, -2, 1, 0, 2, 2, -4, 1, 2, 5, 0;
    0, 0, 0, 0, -1, 1, 0, 1, 1, -1, 1, 1, 2, 1]

private def upper : IntMat :=
  !![-2, 1, 2, -1, -1, 1, 1, -1, 0, 0, -1, 0, 1, 0;
    0, 1, 0, -1, -1, -1, -1, 1, 0, 0, -1, 0, 1, 2;
    0, 0, 1, 0, -1, -1, 2, 0, -1, 0, 0, 0, 0, 0;
    0, 0, 0, -1, 0, 0, -1, 0, 1, 0, -1, 0, 1, 1;
    0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, -1, -1;
    0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, -1, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 1, 0, -1, -1, 0, 1, 1;
    0, 0, 0, 0, 0, 0, 0, 0, -1, 2, 1, 3, -3, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 1, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -1, 0, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -5, 2, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -4;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2]

/-- The two height invariants of the canonical exceptional ray. -/
theorem reference_invariants :
    quadratic (referenceGap : Fin 14 → ℤ) = 2 ∧ cubic (referenceGap : Fin 14 → ℤ) = 6 := by
  decide +kernel

set_option maxHeartbeats 6000000 in
/-- The matching Hessian at `ones − e` has determinant `−4` over the integers. -/
theorem det_hessian_reference_int :
    (hessian ((ones : Fin 14 → ℤ) - referenceGap)).det = -4 := by
  have hL : lower.IsLowerTriangular := by
    have hz : Matrix.of (fun i j => if i < j then lower i j else 0) = (0 : IntMat) := by
      decide +kernel
    intro i j hij
    change i < j at hij
    simpa [hij] using congrArg (fun M : IntMat => M i j) hz
  have hU : upper.IsUpperTriangular := by
    have hz : Matrix.of (fun i j => if j < i then upper i j else 0) = (0 : IntMat) := by
      decide +kernel
    intro i j hij
    change j < i at hij
    simpa [hij] using congrArg (fun M : IntMat => M i j) hz
  have hp : lower * (hessian ((ones : Fin 14 → ℤ) - referenceGap)).submatrix rowOrder id = upper := by
    rw [← Matrix.mulᵣ_eq]
    decide +kernel
  have hl : diagonalProduct lower = 20 := by decide +kernel
  have hu : diagonalProduct upper = -80 := by decide +kernel
  apply det_eq_of_permuted_triangular_product _ lower upper rowOrder _ hL hU hp
  · rw [hl]
    decide
  · rw [hl, hu, rowOrder_sign]
    decide

private theorem comp_vecCons {α β : Type*} {n : ℕ} (f : α → β) (a : α) (v : Fin n → α) :
    f ∘ Matrix.vecCons a v = Matrix.vecCons (f a) (f ∘ v) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

private theorem comp_vecEmpty {α β : Type*} (f : α → β) :
    f ∘ (![] : Fin 0 → α) = ![] := Subsingleton.elim _ _

/-- A ring homomorphism commutes with the matching Hessian. -/
theorem map_hessian {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (g : Fin 14 → R) :
    (hessian g).map f = hessian (f ∘ g) := by
  have hm (M : Fin 14 → Fin 14 → R) :
      (Matrix.of M).map f = Matrix.of ((fun v => f ∘ v) ∘ M) := rfl
  simp only [hessian, hm, comp_vecCons, comp_vecEmpty, Function.comp_apply, map_zero, map_ofNat,
    map_add, map_sub, map_neg, map_mul]

/-- The exact reference determinant after base change to any commutative ring. -/
theorem det_hessian_reference {R : Type*} [CommRing R] :
    (hessian ((ones : Fin 14 → R) - referenceGap)).det = -4 := by
  let f := Int.castRingHom R
  have h := f.map_det (hessian ((ones : Fin 14 → ℤ) - referenceGap))
  change f _ = ((hessian ((ones : Fin 14 → ℤ) - referenceGap)).map f).det at h
  rw [det_hessian_reference_int, map_hessian] at h
  have he : f ∘ ((ones : Fin 14 → ℤ) - referenceGap) = (ones : Fin 14 → R) - referenceGap := by
    funext i
    simp [f, Pi.sub_apply, ones, referenceGap]
  rw [he] at h
  simpa [f] using h.symm

/-- A factored update of a large matrix requires only a smaller determinant. -/
theorem det_sub_factored_update {R ι κ : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι R) (B : Matrix ι κ R) (S : Matrix κ ι R) (t : R) :
    (A - t • ((A * B) * S)).det = A.det * (1 - t • (S * B)).det := by
  have h : A - t • ((A * B) * S) = A * (1 - (t • B) * S) := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul]
  rw [h, Matrix.det_mul, Matrix.det_one_sub_mul_comm, Matrix.mul_smul]

private theorem hessian_sub {R : Type*} [CommRing R] (x y : Fin 14 → R) :
    hessian (x - y) = hessian x - hessian y := by
  rw [sub_eq_add_neg, hessian_add, ← neg_one_smul R y, hessian_smul, neg_one_smul, sub_eq_add_neg]

private def fourCycleAxis {R : Type*} [Ring R] (i : Fin 14) : R :=
  BlockGapCoordinates.ordinaryInt 8 (basisIndex i)

/-- The normalized gap varying only the `2413` contact of the exceptional ray. -/
def fourCycleGap {R : Type*} [CommRing R] (t : R) : Fin 14 → R :=
  referenceGap + t • fourCycleAxis

private theorem map_polar {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a b c : Fin 14 → R) : f (polar a b c) = polar (f ∘ a) (f ∘ b) (f ∘ c) := by
  rw [polar, RingHom.map_dotProduct]
  have he : f ∘ (hessian b *ᵥ c) = hessian (f ∘ b) *ᵥ (f ∘ c) := by
    funext i
    rw [Function.comp_apply, f.map_mulVec, map_hessian]
  rw [he]
  rfl

private theorem reference_axis_coeff_int :
    let e : Fin 14 → ℤ := referenceGap
    let v : Fin 14 → ℤ := fourCycleAxis
    polar e ones v = 1 ∧ quadratic v = 0 ∧
      polar e v e = 2 ∧ polar v e v = 0 ∧ cubic v = 0 := by
  decide +kernel

/-- The quadratic and cubic invariants along the entire four-cycle slice. -/
theorem four_cycle_axis_invariants {R : Type*} [CommRing R] (t : R) :
    quadratic (fourCycleGap t) = 2 * (1 + t) ∧ cubic (fourCycleGap t) = 6 * (1 + t) := by
  let e : Fin 14 → R := referenceGap
  let v : Fin 14 → R := fourCycleAxis
  let f := Int.castRingHom R
  have he : f ∘ (referenceGap : Fin 14 → ℤ) = e := by
    funext i
    simp [f, referenceGap, e]
  have hv : f ∘ (fourCycleAxis : Fin 14 → ℤ) = v := by
    funext i
    simp [f, fourCycleAxis, v]
  have ho : f ∘ (ones : Fin 14 → ℤ) = (ones : Fin 14 → R) := by
    funext i
    simp [ones]
  have hmap (a b c : Fin 14 → ℤ) (z : ℤ) (h : polar a b c = z) :
      polar (f ∘ a) (f ∘ b) (f ∘ c) = (z : R) := by
    rw [← map_polar, h]
    rfl
  obtain ⟨hk, hc⟩ := reference_invariants
  obtain ⟨hkv, hvv, hcv, hcvv, hc3⟩ := reference_axis_coeff_int
  have he2 : quadratic e = 2 := by
    simpa [he, ho, quadratic] using hmap referenceGap ones referenceGap 2 hk
  have he3 : cubic e = 6 := by
    simpa [he, cubic] using hmap referenceGap referenceGap referenceGap 6 hc
  have h₁ : polar e ones v = 1 := by
    simpa [he, hv, ho] using hmap referenceGap ones fourCycleAxis 1 hkv
  have h₂ : quadratic v = 0 := by
    simpa [hv, ho, quadratic] using hmap fourCycleAxis ones fourCycleAxis 0 hvv
  have h₃ : polar e v e = 2 := by
    simpa [he, hv] using hmap referenceGap fourCycleAxis referenceGap 2 hcv
  have h₄ : polar v e v = 0 := by
    simpa [he, hv] using hmap fourCycleAxis referenceGap fourCycleAxis 0 hcvv
  have h₅ : cubic v = 0 := by
    simpa [hv, cubic] using hmap fourCycleAxis fourCycleAxis fourCycleAxis 0 hc3
  have hq : quadratic (e + t • v) = quadratic e + 2*t*polar e ones v + t^2*quadratic v := by
    have hs := polar_exchange_outer e (ones : Fin 14 → R) v
    unfold quadratic
    simp only [polar, add_dotProduct, smul_dotProduct, Matrix.mulVec_add, Matrix.mulVec_smul,
      dotProduct_add, dotProduct_smul, smul_eq_mul] at hs ⊢
    rw [← hs]
    ring
  change quadratic (e + t • v) = _ ∧ cubic (e + t • v) = _
  constructor
  · rw [hq, he2, h₁, h₂]
    ring
  · rw [cubic_add_smul, he3, h₃, h₄, h₅]
    ring

private def axisSlots : Fin 4 → Fin 14 := ![2, 3, 10, 11]

private def axisRows : Matrix (Fin 4) (Fin 14) ℚ :=
  Matrix.of fun i j => if axisSlots i = j then 1 else 0

private def updateColumns : Matrix (Fin 14) (Fin 4) ℚ :=
  (1/2 : ℚ) • !![0, -1, -1, 0;
    0, -2, 0, 0;
    0, 0, 0, 0;
    1, -2, 0, 0;
    -1, -1, 1, 0;
    0, 0, -2, 0;
    0, -1, -1, 0;
    -1, 1, -1, 0;
    1, -1, -1, 0;
    -1, -1, -1, 2;
    1, 0, -2, 0;
    1, -1, -1, 0;
    0, -1, -1, 0;
    1, -1, -1, 0]

private def axisCompression : Matrix (Fin 4) (Fin 4) ℚ :=
  !![0, 0, 0, 0; 1/2, -1, 0, 0; 1/2, 0, -1, 0; 1/2, -1/2, -1/2, 0]

set_option maxHeartbeats 6000000 in
private theorem axis_update :
    (hessian ((ones : Fin 14 → ℚ) - referenceGap) * updateColumns) * axisRows =
      hessian (fourCycleAxis : Fin 14 → ℚ) := by
  rw [← Matrix.mulᵣ_eq, ← Matrix.mulᵣ_eq]
  decide +kernel

private theorem axis_compression : axisRows * updateColumns = axisCompression := by
  decide +kernel

private theorem map_reference_axis {R : Type*} [CommRing R] [Algebra ℚ R] :
    let f := algebraMap ℚ R
    let A := hessian ((ones : Fin 14 → R) - referenceGap)
    let B := updateColumns.map f
    let S := axisRows.map f
    (A * B) * S = hessian (fourCycleAxis : Fin 14 → R) ∧ S * B = axisCompression.map f := by
  let f := algebraMap ℚ R
  have he : f ∘ ((ones : Fin 14 → ℚ) - referenceGap) = (ones : Fin 14 → R) - referenceGap := by
    funext i
    simp [Pi.sub_apply, ones, referenceGap]
  have hv : f ∘ (fourCycleAxis : Fin 14 → ℚ) = (fourCycleAxis : Fin 14 → R) := by
    funext i
    simp [fourCycleAxis]
  exact ⟨by simpa only [Matrix.map_mul, map_hessian, he, hv] using congrArg (Matrix.map · f) axis_update,
    by simpa only [Matrix.map_mul] using congrArg (Matrix.map · f) axis_compression⟩

private theorem compression_det {R : Type*} [CommRing R] [Algebra ℚ R] (t : R) :
    (1 - t • axisCompression.map (algebraMap ℚ R)).det = (1 + t)^2 := by
  have hz : Matrix.of (fun i j => if i < j then axisCompression i j else 0) =
      (0 : Matrix (Fin 4) (Fin 4) ℚ) := by decide +kernel
  have hT : (1 - t • axisCompression.map (algebraMap ℚ R)).IsLowerTriangular := by
    intro i j h
    change i < j at h
    have hij : axisCompression i j = 0 := by
      simpa [h] using congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M i j) hz
    simp [Matrix.sub_apply, Matrix.one_apply_ne (ne_of_lt h), hij]
  rw [Matrix.det_of_isLowerTriangular _ hT, Fin.prod_univ_four]
  simp [axisCompression, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq]
  ring

/-- The exact determinant along the four-cycle slice, including its singular point. -/
theorem det_hessian_four_cycle_axis {R : Type*} [CommRing R] [Algebra ℚ R] (t : R) :
    (hessian ((ones : Fin 14 → R) - fourCycleGap t)).det = -4 * (1 + t)^2 := by
  obtain ⟨hu, hc⟩ := map_reference_axis (R := R)
  rw [fourCycleGap, sub_add_eq_sub_sub, hessian_sub, hessian_smul, ← hu,
    det_sub_factored_update, hc, compression_det, det_hessian_reference]

/-- The denominator-cleared Hessian determinant on the slice is a scaled square.
This holds over polynomial rings as well as at each scalar specialization. -/
theorem cleared_four_cycle_axis_det {R : Type*} [CommRing R] [Algebra ℚ R] (t : R) :
    let g := fourCycleGap t
    (cubic g • hessian (ones : Fin 14 → R) - (3 * quadratic g) • hessian g).det =
      -(3 : R)^14 * (quadratic g)^12 * (4 * (1 + t)^2)^2 := by
  dsimp only
  obtain ⟨hk, hc⟩ := four_cycle_axis_invariants t
  have h : cubic (fourCycleGap t) = 3 * quadratic (fourCycleGap t) := by
    rw [hk, hc]
    ring
  rw [h, ← smul_sub, ← hessian_sub, Matrix.det_smul, det_hessian_four_cycle_axis, hk,
    Fintype.card_fin]
  ring

/-- The eliminant restricts to `−27 Q(t)^2` on the `2413` axis,
where `Q(t) = 4(1+t)^2` and the identity includes `t = −1`. -/
theorem eliminant_four_cycle_axis {R : Type*} [CommRing R] [Algebra ℚ R] (t : R) :
    SpectralEliminant.eliminant (fourCycleGap t) = -(27 : R) * (4 * (1 + t)^2)^2 := by
  let g := fourCycleGap t
  let p := (SpectralHeight.pencil g).det
  obtain ⟨hK, hC⟩ := four_cycle_axis_invariants t
  have hC3 : cubic g = 3 * quadratic g := by
    change cubic (fourCycleGap t) = 3 * quadratic (fourCycleGap t)
    rw [hC, hK]
    ring
  have hEval : p.eval (1 : R) = p.coeff 0 + p.coeff 1 + p.coeff 2 + p.coeff 3 := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_iff.mpr (SpectralHeight.determinant_degree g))]
    simp [p, Finset.sum_range_succ]
  have hElim : SpectralEliminant.eliminant g = 27 * (quadratic g)^2 * p.eval 1 := by
    rw [SpectralEliminant.eliminant, hC3, hEval]
    calc
      _ = 27 * (quadratic g)^2 * (p.coeff 0 + p.coeff 1 + p.coeff 2 +
          quadratic g * (SpectralEliminant.compression g).det) := by dsimp only [p]; ring
      _ = _ := by rw [← SpectralEliminant.cubic_coefficient]
  change SpectralEliminant.eliminant g = _
  rw [hElim, SpectralHeight.determinant_eval g (1 : R), one_smul]
  change 27 * (quadratic (fourCycleGap t))^2 *
    (hessian ((ones : Fin 14 → R) - fourCycleGap t)).det = _
  rw [hK, det_hessian_four_cycle_axis]
  ring

/-- No nonnegative parameter on the `2413` axis gives a rank-two spectral gap. -/
theorem no_rank_two_on_four_cycle_axis (A : Matrix (Fin 4) (Fin 4) ℂ) (hr : A.rank ≤ 2)
    (t M : ℝ) (ht : 0 ≤ t)
    (hg : (fun i => (coordinates A i).re) = M • ones - fourCycleGap t) : False := by
  have hK : quadratic (fourCycleGap t) ≠ 0 := by
    rw [(four_cycle_axis_invariants t).1]
    positivity
  have hE := SpectralEliminant.eliminant_zero_of_rank_two M A hr hg hK
  rw [eliminant_four_cycle_axis] at hE
  exact (mul_ne_zero (by norm_num : -(27 : ℝ) ≠ 0) (by positivity)) hE

end OMA.MDO4.MatchingDetCertificate
