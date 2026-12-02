import MDO4.RealSupport
import MDO4.PairMarginal

/-! In the two strict sign regions represented here, the singleton marginals,
ordered pair differences, and atom bounds determine all the determinant
weights of a real orthogonal matrix. The calibrator uses the determinant of
the real matrix to cover either orientation. Row and column relabeling
reindexes the atoms and marginals, and row and column signs leave the real
determinant weights fixed. Thus the representative tests apply to both
corresponding orbits in `RealSigns.py`. -/

namespace OMA.MDO4.OrthogonalFiber

open scoped BigOperators Matrix

abbrev Perm := Equiv.Perm (Fin 4)
abbrev Orthogonal := Matrix.orthogonalGroup (Fin 4) ℝ

/-- The two dephased representatives of orbit sizes 96 and 72 in `RealSigns.py`. -/
inductive Pattern where
  | orbit96
  | orbit72

def Pattern.entries : Pattern → Matrix (Fin 4) (Fin 4) ℤ
  | .orbit96 => ![![1, 1, 1, 1], ![1, -1, -1, -1], ![1, -1, -1, 1], ![1, -1, 1, -1]]
  | .orbit72 => ![![1, 1, 1, 1], ![1, -1, -1, -1], ![1, -1, -1, 1], ![1, -1, 1, 1]]

/-- An entrywise strict sign match with the chosen representative. -/
def Matches (p : Pattern) (O : Orthogonal) : Prop :=
  ∀ i j, 0 < (p.entries i j : ℝ) * O.val i j

private def singletonIndicator (i a : Fin 4) (σ : Perm) : ℤ :=
  if σ i = a then 1 else 0

private def orderedIndicator (i j a b : Fin 4) (σ : Perm) : ℤ :=
  if σ i = a ∧ σ j = b then 1 else 0

private def differenceIndicator (i j a b : Fin 4) (σ : Perm) : ℤ :=
  orderedIndicator i j a b σ - orderedIndicator i j b a σ

/-- Integer coefficients in the span of singleton and ordered difference indicators. -/
def Pattern.calibrator : Pattern → Perm → ℤ
  | .orbit96, σ =>
      singletonIndicator 0 1 σ + singletonIndicator 1 0 σ +
        differenceIndicator 0 2 0 3 σ + differenceIndicator 0 3 0 2 σ -
        differenceIndicator 1 2 1 2 σ - differenceIndicator 1 3 1 3 σ -
        3 * differenceIndicator 2 3 2 3 σ
  | .orbit72, σ =>
      2 * singletonIndicator 1 0 σ + 2 * singletonIndicator 1 3 σ +
        differenceIndicator 0 2 0 3 σ + 3 * differenceIndicator 0 2 1 2 σ +
        differenceIndicator 1 3 0 1 σ - differenceIndicator 1 3 0 2 σ +
        differenceIndicator 1 3 1 3 σ - differenceIndicator 1 3 2 3 σ

private theorem entry_sq (p : Pattern) : ∀ i j, (p.entries i j)^2 = 1 := by
  cases p <;> decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem calibrator_sign (p : Pattern) : ∀ σ : Perm,
    0 < p.calibrator σ * (Equiv.Perm.sign σ : ℤ) * (∏ i, p.entries i (σ i)) := by
  cases p <;> decide

/-- The first-order marginal of an abstract array of signed weights. -/
noncomputable def singleton (w : Perm → ℝ) (i a : Fin 4) : ℝ :=
  ∑ σ : Perm, if σ i = a then w σ else 0

private noncomputable def ordered (w : Perm → ℝ) (i j a b : Fin 4) : ℝ :=
  ∑ σ : Perm, if σ i = a ∧ σ j = b then w σ else 0

/-- The difference of the two ordered assignments of a pair of columns. -/
noncomputable def orderedDifference (w : Perm → ℝ) (i j a b : Fin 4) : ℝ :=
  ordered w i j a b - ordered w i j b a

private theorem singleton_sum (w : Perm → ℝ) (i a : Fin 4) :
    (∑ σ : Perm, (singletonIndicator i a σ : ℝ) * w σ) = singleton w i a := by
  simp [singletonIndicator, singleton, apply_ite, ite_mul]

private theorem ordered_sum (w : Perm → ℝ) (i j a b : Fin 4) :
    (∑ σ : Perm, (orderedIndicator i j a b σ : ℝ) * w σ) = ordered w i j a b := by
  simp [orderedIndicator, ordered, apply_ite, ite_mul]

private theorem difference_sum (w : Perm → ℝ) (i j a b : Fin 4) :
    (∑ σ : Perm, (differenceIndicator i j a b σ : ℝ) * w σ) = orderedDifference w i j a b := by
  simp [differenceIndicator, orderedDifference, sub_mul, Finset.sum_sub_distrib, ordered_sum]

private theorem calibrator_sum_eq (p : Pattern) (w v : Perm → ℝ)
    (hB : ∀ i a, singleton w i a = singleton v i a)
    (hD : ∀ i j a b, i ≠ j → orderedDifference w i j a b = orderedDifference v i j a b) :
    (∑ σ : Perm, (p.calibrator σ : ℝ) * w σ) = ∑ σ : Perm, (p.calibrator σ : ℝ) * v σ := by
  cases p <;>
    simp only [Pattern.calibrator, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
      add_mul, sub_mul, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, singleton_sum, difference_sum, hB,
      hD 0 2 _ _ (by decide), hD 0 3 _ _ (by decide), hD 1 2 _ _ (by decide),
      hD 1 3 _ _ (by decide), hD 2 3 _ _ (by decide)]

private theorem det_sq (O : Orthogonal) : O.val.det^2 = 1 := by
  have h := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).mp O.property)
  simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, pow_two] using h

private theorem weight_real (O : Orthogonal) (σ : Perm) :
    weight (complexOrthogonal O) σ =
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * (∏ i, O.val i (σ i)) * O.val.det := by
  let U := complexOrthogonal O
  have hd : U.val.det = (O.val.det : ℂ) := (RingHom.map_det Complex.ofRealHom O.val).symm
  have hs : (star U.val).det = (O.val.det : ℂ) := by
    rw [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, hd, Complex.star_def]
    simp
  have hp : (∏ i, U.val i (σ i)) = ((∏ i, O.val i (σ i) : ℝ) : ℂ) :=
    (Complex.ofReal_prod Finset.univ (fun i => O.val i (σ i))).symm
  change weight U σ = _
  rw [weight, hs, hp, ← Complex.ofReal_intCast (Equiv.Perm.sign σ : ℤ),
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]

private theorem weight_real_sq (O : Orthogonal) (σ : Perm) :
    weight (complexOrthogonal O) σ ^ 2 =
      ∏ i, singleton (weight (complexOrthogonal O)) i (σ i) := by
  have hs : (((Equiv.Perm.sign σ : ℤ) : ℝ))^2 = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hB (i a : Fin 4) : singleton (weight (complexOrthogonal O)) i a = O.val i a ^ 2 := by
    change rowMarginal (complexOrthogonal O) i a = _
    rw [rowMarginal_eq_normSq]
    change Complex.normSq (O.val i a : ℂ) = _
    simp [Complex.normSq_apply, pow_two]
  rw [weight_real, mul_pow, mul_pow, det_sq, hs, one_mul, mul_one, ← Finset.prod_pow]
  simp only [hB]

private theorem calibrator_weight_pos (p : Pattern) (O : Orthogonal) (h : Matches p O)
    (σ : Perm) : 0 < (O.val.det * (p.calibrator σ : ℝ)) * weight (complexOrthogonal O) σ := by
  let S (i : Fin 4) := (p.entries i (σ i) : ℝ)
  let T (i : Fin 4) := S i * O.val i (σ i)
  have hs (i : Fin 4) : (S i)^2 = 1 := by
    change ((p.entries i (σ i) : ℝ))^2 = 1
    exact_mod_cast entry_sq p i (σ i)
  have hT : 0 < ∏ i, T i := Finset.prod_pos fun i _ => h i (σ i)
  have hp : (∏ i, O.val i (σ i)) = (∏ i, S i) * (∏ i, T i) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    change O.val i (σ i) = S i * (S i * O.val i (σ i))
    rw [← mul_assoc, ← pow_two, hs, one_mul]
  have hc : (0 : ℝ) < (p.calibrator σ : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, S i := by
    dsimp only [S]
    exact_mod_cast calibrator_sign p σ
  rw [weight_real, hp]
  calc
    0 < ((p.calibrator σ : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, S i) * (∏ i, T i) :=
      mul_pos hc hT
    _ = O.val.det * (p.calibrator σ : ℝ) *
          (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((∏ i, S i) * (∏ i, T i)) * O.val.det) := by
      linear_combination
        -((p.calibrator σ : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, S i) *
          (∏ i, T i) * det_sq O

private theorem eq_of_calibrator {w v L : Perm → ℝ}
    (hpos : ∀ σ, 0 < L σ * v σ)
    (hsum : (∑ σ : Perm, L σ * w σ) = ∑ σ : Perm, L σ * v σ)
    (hcap : ∀ σ, w σ ^ 2 ≤ v σ ^ 2) : w = v := by
  have h (σ : Perm) : 0 ≤ L σ * (v σ - w σ) := by
    have habs := (sq_le_sq.mp (hcap σ))
    rcases mul_pos_iff.mp (hpos σ) with ⟨hL, hv⟩ | ⟨hL, hv⟩
    · rw [abs_of_pos hv] at habs
      exact mul_nonneg hL.le (sub_nonneg.mpr ((abs_le.mp habs).2))
    · rw [abs_of_neg hv] at habs
      exact mul_nonneg_of_nonpos_of_nonpos hL.le (sub_nonpos.mpr (by
        simpa only [neg_neg] using (abs_le.mp habs).1))
  have hz : (∑ σ : Perm, L σ * (v σ - w σ)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, hsum, sub_self]
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun σ _ => h σ)).mp hz
  funext σ
  have hL : L σ ≠ 0 := by
    intro h0
    simpa [h0] using hpos σ
  exact (sub_eq_zero.mp ((mul_eq_zero.mp (hzero σ (Finset.mem_univ _))).resolve_left hL)).symm

/-- In either sign region, singleton masses and ordered differences determine
the signed array among arrays satisfying the atom bounds. -/
theorem eq_real_weight (p : Pattern) (O : Orthogonal) (h : Matches p O) (w : Perm → ℝ)
    (hB : ∀ i a, singleton w i a = singleton (weight (complexOrthogonal O)) i a)
    (hD : ∀ i j a b, i ≠ j → orderedDifference w i j a b =
      orderedDifference (weight (complexOrthogonal O)) i j a b)
    (hcap : ∀ σ, w σ ^ 2 ≤ ∏ i, singleton w i (σ i)) :
    w = weight (complexOrthogonal O) := by
  let L (σ : Perm) := O.val.det * (p.calibrator σ : ℝ)
  apply eq_of_calibrator (L := L) (calibrator_weight_pos p O h)
  · simp only [L, mul_assoc, ← Finset.mul_sum, calibrator_sum_eq p w _ hB hD]
  · intro σ
    simpa only [hB, ← weight_real_sq] using hcap σ

/-- A complex unitary with the same entry moduli as a matrix in either real
sign region has all the same signed determinant weights. -/
theorem complex_weight_eq_of_normSq (p : Pattern) (O : Orthogonal) (h : Matches p O)
    (U : unitary (Matrix (Fin 4) (Fin 4) ℂ))
    (hB : ∀ i a, Complex.normSq (U.val i a) = (O.val i a)^2) :
    weight U = weight (complexOrthogonal O) := by
  have hb (i a : Fin 4) : rowMarginal U i a = rowMarginal (complexOrthogonal O) i a := by
    rw [rowMarginal_eq_normSq, rowMarginal_eq_normSq, hB]
    change (O.val i a)^2 = Complex.normSq (O.val i a : ℂ)
    simp [Complex.normSq_apply, pow_two]
  apply eq_real_weight p O h (weight U) hb
  · intro i j a b hij
    have hD (V : unitary (Matrix (Fin 4) (Fin 4) ℂ)) : orderedDifference (weight V) i j a b =
        rowMarginal V i a * rowMarginal V j b - rowMarginal V i b * rowMarginal V j a :=
      orderedPairMass_sub_swap V i j a b hij
    rw [hD U, hD (complexOrthogonal O)]
    simp only [hb]
  · exact weight_sq_le_prod_rowMarginal U

end OMA.MDO4.OrthogonalFiber
