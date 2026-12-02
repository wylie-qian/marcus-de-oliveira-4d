import MDO4.PolynomialBounds
import MDO4.BlockGapCoordinates

/-! Uniform integer coefficient bounds on the affine ordinary-block sections. -/
namespace OMA.MDO4.SpectralCoefficientBound

open scoped BigOperators Matrix
open Matrix MvPolynomial SpectralMatching SpectralCubic PolynomialBounds

set_option maxRecDepth 24000

variable {ι : Type*}
private abbrev P (ι : Type*) := MvPolynomial ι ℤ
private abbrev Vec (R : Type*) := Fin 14 → R

private def unitVector {R : Type*} [Zero R] [One R] (r : Fin 14) : Vec R := Pi.single r 1

private def tensor (r i j : Fin 14) : ℤ := hessian (unitVector r : Vec ℤ) i j

private theorem tensor_bound : ∀ i j, (∑ r, (tensor r i j).natAbs) ≤ 15 := by
  intro i
  fin_cases i <;> decide +kernel

private noncomputable def hessianLinear (R : Type*) [CommRing R] :
    Vec R →ₗ[R] Matrix (Fin 14) (Fin 14) R where
  toFun := hessian
  map_add' := hessian_add
  map_smul' := hessian_smul

private theorem hessian_expansion (g : Vec (P ι)) (i j : Fin 14) :
    hessian g i j = ∑ r, g r * C (tensor r i j) := by
  classical
  have hvec : ∑ r, g r • (unitVector r : Vec (P ι)) = g := by
    funext s
    simp [unitVector, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  have hlin := congrArg (hessianLinear (P ι)) hvec.symm
  simp only [map_sum, map_smul] at hlin
  have h := congrArg (fun H : Matrix (Fin 14) (Fin 14) (P ι) => H i j) hlin
  change hessian g i j = (∑ r, g r • hessian (unitVector r : Vec (P ι))) i j at h
  rw [h, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro r _
  have hc : (C : ℤ →+* P ι) ∘ unitVector r = (unitVector r : Vec (P ι)) := by
    funext s
    by_cases e : s = r <;> simp [unitVector, e]
  have hm := SpectralEliminant.map_hessian (C : ℤ →+* P ι) (unitVector r)
  rw [hc] at hm
  simp only [Matrix.smul_apply, smul_eq_mul, ← hm, Matrix.map_apply, tensor]

/-- The largest sum of absolute linear coefficients in any Hessian entry is 15. -/
theorem hessian_bound (g : Vec (P ι)) {b : ℕ} (hg : ∀ r, Majorized (g r) b) (i j : Fin 14) :
    Majorized (hessian g i j) (15*b) := by
  rw [hessian_expansion]
  have h := PolynomialBounds.sum Finset.univ (fun r => g r * C (tensor r i j))
    (fun r => b * (tensor r i j).natAbs) (fun r _ => PolynomialBounds.mul (hg r) (intConstant _))
  apply mono h
  rw [← Finset.mul_sum, Nat.mul_comm]
  exact Nat.mul_le_mul_right _ (tensor_bound i j)

/-- The ordinary block section with one independent variable per chosen axis. -/
noncomputable def sectionGap {s : ℕ} (axes : Fin s → Fin 13) : Vec (P (Fin s)) :=
  fun i => C (BlockGapCoordinates.exceptionalInt (basisIndex i)) +
    ∑ a : Fin s, X a * C (BlockGapCoordinates.ordinaryInt (axes a) (basisIndex i))

private theorem reference_bound : ∀ i : Fin 24, (BlockGapCoordinates.exceptionalInt i).natAbs ≤ 2 := by
  decide +kernel

private theorem block_bound : ∀ a i, (BlockGapCoordinates.ordinaryInt a i).natAbs ≤ 1 := by decide +kernel

/-- Every gap coordinate on a six-axis section has coefficient mass at most eight. -/
theorem sectionGap_bound {s : ℕ} (axes : Fin s → Fin 13) (hs : s ≤ 6) (i : Fin 14) :
    Majorized (sectionGap axes i) 8 := by
  have he := mono (intConstant (ι := Fin s) (BlockGapCoordinates.exceptionalInt (basisIndex i)))
    (reference_bound (basisIndex i))
  have ho (a : Fin s) : Majorized (X a * C (BlockGapCoordinates.ordinaryInt (axes a) (basisIndex i))) 1 := by
    simpa using PolynomialBounds.mul (variable_bound a) (mono (intConstant _) (block_bound _ _))
  have h := PolynomialBounds.add he (sum_uniform _ _ ho)
  exact mono h (by simpa using (show 2+s ≤ 8 by omega))

private theorem polar_bound (x y z : Vec (P ι)) {a b c : ℕ} (hx : ∀ i, Majorized (x i) a)
    (hy : ∀ i, Majorized (y i) b) (hz : ∀ i, Majorized (z i) c) :
    Majorized (polar x y z) (14*(a*(14*((15*b)*c)))) := by
  have hv (i : Fin 14) : Majorized ((hessian y *ᵥ z) i) (14*((15*b)*c)) :=
    sum_uniform _ _ (fun j => PolynomialBounds.mul (hessian_bound y hy i j) (hz j))
  exact sum_uniform _ _ (fun i => PolynomialBounds.mul (hx i) (hv i))

private theorem quadratic_bound (g : Vec (P ι)) (hg : ∀ i, Majorized (g i) 8) :
    Majorized (quadratic g) 188160 :=
  polar_bound g ones g hg (fun _ => PolynomialBounds.one) hg

private theorem cubic_bound (g : Vec (P ι)) (hg : ∀ i, Majorized (g i) 8) :
    Majorized (cubic g) 1505280 := polar_bound g g g hg hg hg

private theorem integral_basis_small : ∀ i j,
    ((SpectralHeight.basis : Matrix (Fin 14) (Fin 14) ℤ) i j).natAbs ≤ 1 := by
  intro i
  fin_cases i <;> decide +kernel

private theorem basis_entry (i j : Fin 14) :
    Majorized ((SpectralHeight.basis : Matrix (Fin 14) (Fin 14) (P ι)) i j) 1 := by
  have hb := mono (intConstant (ι := ι) ((SpectralHeight.basis : Matrix (Fin 14) (Fin 14) ℤ) i j))
    (integral_basis_small i j)
  simpa [SpectralHeight.basis] using hb

private theorem compression_bound (g : Vec (P ι)) (hg : ∀ i, Majorized (g i) 8) :
    Majorized (SpectralEliminant.compression g).det ((9 : ℕ).factorial * 23520^9) := by
  let T : Matrix (Fin 14) (Fin 14) (P ι) := SpectralHeight.basis
  have hfirst (i j : Fin 14) : Majorized ((Tᵀ * hessian g) i j) 1680 :=
    matrix_mul Tᵀ (hessian g) 1 120 (fun i j => basis_entry j i) (hessian_bound g hg) i j
  have hlast (i j : Fin 14) : Majorized ((Tᵀ * hessian g * T) i j) 23520 :=
    matrix_mul _ T 1680 1 hfirst basis_entry i j
  apply determinant (SpectralEliminant.compression g) 23520
  intro i j
  exact hlast _ _

private abbrev heightBound : ℕ := (14 : ℕ).factorial * 150^14

private theorem height_bound (g : Vec (P ι)) (hg : ∀ i, Majorized (g i) 8) (m : ℤ)
    (hm : m.natAbs ≤ 2) :
    Majorized ((SpectralHeight.pencil g).det.eval (C m)) heightBound := by
  rw [SpectralHeight.determinant_eval]
  apply determinant _ 150
  apply hessian_bound (b := 10) (C m • ones - g)
  intro i
  change Majorized (C m * 1 - g i) 10
  rw [mul_one]
  exact PolynomialBounds.sub (mono (intConstant m) hm) (hg i)

private noncomputable abbrev heightValue (g : Vec (P ι)) (m : ℤ) := (SpectralHeight.pencil g).det.eval (C m)

private theorem eval_cubic {R : Type*} [CommRing R] (p : Polynomial R) (hd : p.natDegree ≤ 3) (x : R) :
    p.eval x = p.coeff 0 + p.coeff 1*x + p.coeff 2*x^2 + p.coeff 3*x^3 := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_iff.mpr hd)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, mul_one]

private theorem height_values (g : Vec (P ι)) (m : ℤ) :
    heightValue g m = (SpectralHeight.pencil g).det.coeff 0 +
      (SpectralHeight.pencil g).det.coeff 1 * C m +
      (SpectralHeight.pencil g).det.coeff 2 * (C m)^2 +
      (SpectralHeight.pencil g).det.coeff 3 * (C m)^3 :=
  eval_cubic _ (SpectralHeight.determinant_degree g) (C m)

private theorem six_eliminant (g : Vec (P ι)) :
    6 * SpectralEliminant.eliminant g =
      162 * (quadratic g)^2 * heightValue g 0 +
      9 * cubic g * quadratic g * (6*heightValue g 1 - 2*heightValue g (-1) -
        3*heightValue g 0 - heightValue g 2) +
      9 * (cubic g)^2 * (heightValue g 1 + heightValue g (-1) - 2*heightValue g 0) +
      6 * (cubic g)^3 * (SpectralEliminant.compression g).det := by
  simp only [SpectralEliminant.eliminant, height_values, map_zero, map_one, map_neg, map_ofNat]
  ring

private theorem scalar (n : ℕ) : Majorized (n : P ι) n := by simpa using natConstant (ι := ι) n

/-- Every eliminant coefficient on every six-axis section has absolute value at most 2^214. -/
theorem eliminant_coeff_bound {s : ℕ} (axes : Fin s → Fin 13) (hs : s ≤ 6) (e : Fin s →₀ ℕ) :
    |coeff e (SpectralEliminant.eliminant (sectionGap axes))| ≤ (2 : ℤ)^214 := by
  let g := sectionGap axes
  have hg : ∀ i, Majorized (g i) 8 := sectionGap_bound axes hs
  have hk := quadratic_bound g hg
  have hc := cubic_bound g hg
  have h₀ := height_bound g hg 0 (by decide)
  have h₁ := height_bound g hg 1 (by decide)
  have hm := height_bound g hg (-1) (by decide)
  have h₂ := height_bound g hg 2 (by decide)
  have hd₁ := PolynomialBounds.sub (PolynomialBounds.sub (PolynomialBounds.sub
    (PolynomialBounds.mul (scalar 6) h₁) (PolynomialBounds.mul (scalar 2) hm))
    (PolynomialBounds.mul (scalar 3) h₀)) h₂
  have hd₂ := PolynomialBounds.sub (PolynomialBounds.add h₁ hm) (PolynomialBounds.mul (scalar 2) h₀)
  have a := PolynomialBounds.mul (PolynomialBounds.mul (scalar 162) (PolynomialBounds.pow hk 2)) h₀
  have b := PolynomialBounds.mul (PolynomialBounds.mul (PolynomialBounds.mul (scalar 9) hc) hk) hd₁
  have c := PolynomialBounds.mul (PolynomialBounds.mul (scalar 9) (PolynomialBounds.pow hc 2)) hd₂
  have d := PolynomialBounds.mul (PolynomialBounds.mul (scalar 6) (PolynomialBounds.pow hc 3))
    (compression_bound g hg)
  have hbig : Majorized (6 * SpectralEliminant.eliminant g) (2^214) := by
    rw [six_eliminant]
    exact mono (PolynomialBounds.add (PolynomialBounds.add (PolynomialBounds.add a b) c) d) (by decide +kernel)
  have h := abs_coeff_le hbig e
  have hm6 : (6 : P (Fin s)) = C (6 : ℤ) := by norm_num
  rw [hm6, coeff_C_mul, abs_mul] at h
  norm_num at h
  change |coeff e (SpectralEliminant.eliminant g)| ≤ _
  omega

end OMA.MDO4.SpectralCoefficientBound
