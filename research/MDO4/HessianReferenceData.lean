import MDO4.ExactDeterminant
import MDO4.HessianReferenceSigns
import MDO4.SpectralTangent

/-! Exact matching Hessian signs at eleven rational reference points. -/

namespace OMA.MDO4.HessianReferenceData

open scoped BigOperators Matrix
open Matrix SpectralMatching SpectralCubic SpectralTangent
open BlockGapCoordinates (exceptionalInt ordinaryInt)

private abbrev Vec (R : Type*) := Fin 14 → R
private abbrev Mat (R : Type*) := Matrix (Fin 14) (Fin 14) R

/-- The ordinary axes of the references, with a zero last coordinate in the five-axis case. -/
def axes : Fin 11 → Fin 6 → Fin 13 :=
  ![
    ![7, 8, 9, 10, 11, 12],
    ![7, 8, 9, 10, 11, 12],
    ![0, 1, 9, 10, 11, 12],
    ![0, 1, 2, 7, 9, 12],
    ![0, 3, 4, 7, 9, 12],
    ![0, 1, 3, 8, 9, 11],
    ![3, 7, 8, 9, 10, 11],
    ![3, 7, 8, 9, 10, 12],
    ![0, 7, 8, 9, 11, 12],
    ![0, 7, 8, 9, 10, 11],
    ![0, 7, 8, 9, 10, 11]]

/-- A common denominator for the ordinary coefficients and the canonical matching height. -/
def denominator : Fin 11 → ℤ :=
  ![3, 1, 536, 26, 350, 4070, 3, 3, 3, 3, 2961]

/-- Ordinary coefficients multiplied by the common denominator. -/
def numerators : Fin 11 → Fin 6 → ℤ :=
  ![
    ![6, 6, 6, 6, 5, 0],
    ![1, 1, 1, 1, 1, 1],
    ![2144, 67, 5360, 5360, 536, 536],
    ![13, 13, 13, 312, 312, 312],
    ![175, 175, 175, 2800, 126350, 2800],
    ![2035, 2035, 2035, 57498, 48840, 48840],
    ![0, 6, 6, 6, 6, 5],
    ![0, 6, 6, 6, 6, 5],
    ![0, 6, 6, 5, 6, 6],
    ![0, 6, 6, 6, 6, 5],
    ![74448, 2961, 2961, 8883, 8883, 2961]]

private def heightNumerator : Fin 11 → ℤ :=
  ![8, 2, 516, 27, 361, 4224, 8, 8, 8, 8, 3584]

private def pivot : Fin 11 → Fin 12 → Fin 14 :=
  ![
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12]]

private def omitted : Fin 11 → Fin 2 → Fin 14 :=
  ![
    ![11, 13],
    ![11, 13],
    ![10, 13],
    ![11, 13],
    ![12, 13],
    ![12, 13],
    ![11, 13],
    ![11, 13],
    ![12, 13],
    ![11, 13],
    ![11, 13]]

private def liftDenominator : Fin 11 → ℤ :=
  ![40, 1, 197560, 9, 34029, 2550944, 40, 250, 120, 40, 2781696]

private def liftRows : Fin 11 → Fin 2 → Fin 12 → ℤ :=
  ![
    ![![0, 20, -20, 0, 0, 20, -20, 0, 0, -40, 0, 0], ![20, 0, -20, -8, 32, 0, -80, -37, -125, 0, 8, 80]],
    ![![0, 0, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0], ![0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 1]],
    ![![0, 237072, 0, 197560, 39512, -237072, 0, -39512, 0, 0, 0, 0], ![-231730, -58293, 261055, -21930, 123522, -31977, -109120, 127908, -197560, 248325, 248325, -187510]],
    ![![0, 16, -16, 0, 0, 0, 3, -4, 0, -1, -12, 0], ![0, 16, 0, 12, 4, 0, 3, -4, -1, 0, -12, -3]],
    ![![28512, -15296688, 1001376, -14410512, 76248, 18612, -164538, 285912, 6840, 94734, 652212, 457974], ![-16416, 8807184, -498180, 8349208, -19152, -10716, 94734, -164616, -10469, -48013, -375516, -229653]],
    ![![-2115872, -200046528, -1171632, -171818592, -50011632, -347424, -39841120, 977328, -20858112, 144352624, 33088, 13187328], ![6479858, 649790614, 3588123, 526194438, 153160623, 1223420, 129825696, -2993067, 44745888, -442079911, -101332, -40386192]],
    ![![0, 20, -20, 0, 0, 20, -20, 0, 0, -40, 0, 0], ![20, 0, -20, -8, 32, 0, -80, -37, -125, 0, 8, 80]],
    ![![0, 125, -125, 0, 0, 125, -125, 0, 0, -250, 0, 0], ![40, 0, -40, 16, -74, 0, -160, 64, -80, 0, -16, 160]],
    ![![40, 128, 0, -16, 64, 22, 160, -74, 0, 80, 16, 80], ![20, 64, 60, -8, 32, 11, 80, -37, -120, 160, 8, 160]],
    ![![0, 20, -20, 0, 0, 20, -20, 0, 0, -40, 0, 0], ![20, 0, -20, -8, 32, 0, -80, -37, -125, 0, 8, 80]],
    ![![0, -63051776, -5563392, -38943744, -29671424, 63051776, 0, 26889728, 0, 2781696, 30598656, 0], ![4317090, -58873792, -2497344, -38840928, -30245728, 66304960, 4020144, 26208991, -3123057, 5522592, 30841200, 154770]]]

private def integerGap (r : Fin 11) : Vec ℤ := fun i =>
  denominator r * exceptionalInt (basisIndex i) +
    ∑ j, numerators r j * ordinaryInt (axes r j) (basisIndex i)

private def integerScore (r : Fin 11) : Vec ℤ := heightNumerator r • ones - integerGap r

private def integerHessian (r : Fin 11) : Mat ℤ := hessian (integerScore r)

private def principalBlock (r : Fin 11) : Matrix (Fin 12) (Fin 12) ℤ :=
  (integerHessian r).submatrix (pivot r) (pivot r)

private def integerLift (r : Fin 11) : Matrix (Fin 14) (Fin 12) ℤ :=
  Matrix.of fun i j => if i = omitted r 0 then liftRows r 0 j else
    if i = omitted r 1 then liftRows r 1 j else if i = pivot r j then liftDenominator r else 0

private theorem pivot_injective : ∀ r, Function.Injective (pivot r) := by decide +kernel

private theorem denominator_pos : ∀ r, 0 < denominator r ∧ 0 < liftDenominator r := by decide +kernel

set_option maxRecDepth 20000 in
private theorem height_check (r : Fin 11) : quadratic (integerGap r) ≠ 0 ∧
    3 * quadratic (integerGap r) * heightNumerator r = cubic (integerGap r) := by
  fin_cases r <;> decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem factor_check (r : Fin 11) :
    liftDenominator r ^ 2 • integerHessian r = (integerLift r * principalBlock r) * (integerLift r)ᵀ := by
  fin_cases r <;> decide +kernel

set_option maxRecDepth 48000 in
set_option maxHeartbeats 16000000 in
private theorem determinant_check (r : Fin 11) : ExactDeterminant.evaluateFast (principalBlock r) < 0 := by
  fin_cases r <;> decide +kernel

/-- The reference gaps with exceptional coefficient one. -/
noncomputable def gap (r : Fin 11) : Vec ℝ :=
  ((denominator r : ℝ)⁻¹) • ((Int.castRingHom ℝ) ∘ integerGap r)

/-- The normalized gap has the recorded rational ordinary coefficients. -/
theorem gap_apply (r : Fin 11) (i : Fin 14) :
    gap r i = (exceptionalInt (basisIndex i) : ℝ) +
      ∑ j, ((numerators r j : ℝ) / (denominator r : ℝ)) * (ordinaryInt (axes r j) (basisIndex i) : ℝ) := by
  have hden : (denominator r : ℝ) ≠ 0 := by
    exact_mod_cast (denominator_pos r).1.ne'
  simp only [gap, integerGap, Function.comp_apply, Pi.smul_apply, smul_eq_mul,
    Int.coe_castRingHom, Int.cast_add, Int.cast_mul, Int.cast_sum, mul_add]
  rw [← mul_assoc, inv_mul_cancel₀ hden, one_mul, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [div_eq_mul_inv]
  ring

/-- The actual reference Hessians at their canonical cubic heights. -/
noncomputable def matrix (r : Fin 11) : Mat ℝ := hessian (heightScore (gap r))

private theorem map_quadratic {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (g : Vec R) : f (quadratic g) = quadratic (f ∘ g) := by
  have h : f ∘ (ones : Vec R) = (ones : Vec S) := by funext i; simp [ones]
  rw [quadratic, SpectralEliminant.map_polar, h]
  rfl

private theorem map_cubic {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (g : Vec R) : f (cubic g) = cubic (f ∘ g) :=
  SpectralEliminant.map_polar f g g g

private theorem quadratic_smul (s : ℝ) (g : Vec ℝ) : quadratic (s • g) = s^2 * quadratic g := by
  simp only [quadratic, polar, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

private theorem cubic_smul (s : ℝ) (g : Vec ℝ) : cubic (s • g) = s^3 * cubic g := by
  simp only [cubic, polar, hessian_smul, smul_mulVec, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

private theorem nonzero_quadratic_cast (r : Fin 11) :
    quadratic ((Int.castRingHom ℝ) ∘ integerGap r) ≠ 0 := by
  rw [← map_quadratic]
  change (↑(quadratic (integerGap r) : ℤ) : ℝ) ≠ 0
  exact Int.cast_ne_zero.mpr (height_check r).1

/-- The height is well defined at all eleven references. -/
theorem quadratic_ne_zero (r : Fin 11) : quadratic (gap r) ≠ 0 := by
  have hd : (0 : ℝ) < denominator r := by exact_mod_cast (denominator_pos r).1
  rw [gap, quadratic_smul]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hd.ne')) (nonzero_quadratic_cast r)

private theorem height_value (r : Fin 11) :
    cubic (gap r) / (3 * quadratic (gap r)) = (denominator r : ℝ)⁻¹ * (heightNumerator r : ℝ) := by
  let v := (Int.castRingHom ℝ) ∘ integerGap r
  have hd : (0 : ℝ) < denominator r := by exact_mod_cast (denominator_pos r).1
  have hK : quadratic v ≠ 0 := nonzero_quadratic_cast r
  have h : 3 * quadratic v * (heightNumerator r : ℝ) = cubic v := by
    have h' := congrArg (Int.castRingHom ℝ) (height_check r).2
    simpa only [v, map_mul, map_ofNat, map_quadratic, map_cubic, Int.coe_castRingHom] using h'
  change cubic ((denominator r : ℝ)⁻¹ • v) / (3 * quadratic ((denominator r : ℝ)⁻¹ • v)) = _
  rw [cubic_smul, quadratic_smul, ← h]
  field_simp [hd.ne', hK]

private theorem scaled_reference (r : Fin 11) :
    (denominator r : ℝ) • matrix r = (integerHessian r).map (Int.castRingHom ℝ) := by
  have hd : (0 : ℝ) < denominator r := by exact_mod_cast (denominator_pos r).1
  rw [matrix, ← hessian_smul, integerHessian, SpectralEliminant.map_hessian]
  congr 1
  rw [heightScore, height_value]
  funext i
  simp only [gap, integerScore, Pi.smul_apply, Pi.sub_apply, Function.comp_apply, ones,
    smul_eq_mul, mul_one, Int.coe_castRingHom, Int.cast_sub]
  field_simp [hd.ne']

private theorem map_integer_smul (u : ℤ) (A : Mat ℤ) :
    (u • A).map (Int.castRingHom ℝ) = (u : ℝ) • A.map (Int.castRingHom ℝ) := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Int.coe_castRingHom, Int.cast_mul]

/-- Each of the eleven rational reference Hessians has rank twelve and a strictly negative
degree-two characteristic coefficient. -/
theorem rank_and_sign (r : Fin 11) : (matrix r).rank = 12 ∧ (matrix r).charpoly.coeff 2 < 0 := by
  let f := Int.castRingHom ℝ
  let L := (integerLift r).map f
  let B := (principalBlock r).map f
  let e : Fin 12 ↪ Fin 14 := ⟨pivot r, pivot_injective r⟩
  have hd : (0 : ℝ) < denominator r := by exact_mod_cast (denominator_pos r).1
  have hl : (0 : ℝ) < liftDenominator r := by exact_mod_cast (denominator_pos r).2
  have hFactor : ((liftDenominator r : ℝ)^2 * (denominator r : ℝ)) • matrix r = L * B * Lᵀ := by
    rw [mul_smul, scaled_reference]
    have h := congrArg (fun A : Mat ℤ => A.map f) (factor_check r)
    simpa only [f, map_integer_smul, Int.cast_pow, Matrix.map_mul, Matrix.transpose_map, L, B] using h
  have hB : B.det < 0 := by
    change (f.mapMatrix (principalBlock r)).det < 0
    rw [← RingHom.map_det, ← ExactDeterminant.evaluateFast_eq_det]
    change (ExactDeterminant.evaluateFast (principalBlock r) : ℝ) < 0
    exact_mod_cast determinant_check r
  have hMinor : ((matrix r).submatrix e e).det < 0 := by
    have h := congrArg (fun A : Mat ℝ => (A.submatrix e e).det) (scaled_reference r)
    change ((denominator r : ℝ) • (matrix r).submatrix e e).det = B.det at h
    rw [Matrix.det_smul, Fintype.card_fin] at h
    apply (mul_lt_mul_iff_of_pos_left (pow_pos hd 12)).1
    simpa only [h, mul_zero] using hB
  exact HessianReferenceSigns.rank_and_sign_of_factorization (matrix r) L B _
    (mul_pos (sq_pos_of_pos hl) hd) hFactor hB e hMinor

end OMA.MDO4.HessianReferenceData
