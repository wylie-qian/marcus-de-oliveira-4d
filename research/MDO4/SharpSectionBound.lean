import MDO4.SpectralCoefficientBound
import MDO4.SharpSectionBoundData

/-! Directional coefficient bounds for the encoded matching sections. -/

namespace OMA.MDO4.SharpSectionBound

open scoped BigOperators Matrix
open Matrix MvPolynomial SpectralMatching SpectralCubic SpectralHeight SpectralEliminant
open PolynomialBounds
open SharpSectionBoundData
open SpectralCoefficientBound (sectionGap)

set_option maxRecDepth 24000
set_option maxHeartbeats 50000000
set_option Elab.async false

private abbrev P (s : ℕ) := MvPolynomial (Fin s) ℤ
private abbrev Vec (R : Type*) := Fin 14 → R
private abbrev Mat (R : Type*) := Matrix (Fin 14) (Fin 14) R
private abbrev Compressed (R : Type*) := Matrix (Fin 9) (Fin 9) R

private theorem sum_embedding {α β : Type*} [Fintype α] [Fintype β]
    (emb : α ↪ β) (b : β → ℕ) : (∑ i, b (emb i)) ≤ ∑ j, b j := by
  classical
  calc
    _ = ∑ j ∈ (Finset.univ : Finset α).map emb, b j := by rw [Finset.sum_map]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)

/-- Bound a determinant by a product of column sums of absolute coefficient bounds. -/
theorem determinant_column_sums {ι α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α (MvPolynomial ι ℤ)) (b : α → α → ℕ) (hb : ∀ i j, Majorized (A i j) (b i j)) :
    Majorized A.det (∏ j, ∑ i, b i j) := by
  classical
  rw [Matrix.det_apply]
  have h (σ : Equiv.Perm α) : Majorized (∏ i, A (σ i) i) (∏ i, b (σ i) i) :=
    PolynomialBounds.prod Finset.univ _ _ (fun i _ => hb _ _)
  have hs (σ : Equiv.Perm α) :
      Majorized (Equiv.Perm.sign σ • ∏ i, A (σ i) i) (∏ i, b (σ i) i) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e
    · simpa [e] using h σ
    · simpa [e] using PolynomialBounds.neg (h σ)
  apply mono (PolynomialBounds.sum Finset.univ _ _ (fun σ _ => hs σ))
  rw [Fintype.prod_sum (fun j i => b i j)]
  let emb : Equiv.Perm α ↪ (α → α) := ⟨fun σ => σ, Equiv.coe_fn_injective⟩
  exact sum_embedding emb (fun u => ∏ j, b (u j) j)

private def label {s : ℕ} (axes : Fin s ↪ Fin 13) : Fin (s+1) ↪ Fin 14 where
  toFun := Fin.cases 0 (fun a => (axes a).succ)
  inj' := by
    intro i j h
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => rfl
      | succ j => exact False.elim ((Fin.succ_ne_zero (axes j)) h.symm)
    | succ i =>
      induction j using Fin.cases with
      | zero => exact False.elim ((Fin.succ_ne_zero (axes i)) h)
      | succ j => exact congrArg Fin.succ (axes.injective (Fin.succ_injective _ h))

@[simp] private theorem label_zero {s : ℕ} (axes : Fin s ↪ Fin 13) : label axes 0 = 0 := rfl

@[simp] private theorem label_succ {s : ℕ} (axes : Fin s ↪ Fin 13) (a : Fin s) :
    label axes a.succ = (axes a).succ := by
  change Fin.cases (motive := fun _ : Fin (s+1) => Fin 14) 0 (fun i => (axes i).succ) a.succ = _
  rw [Fin.cases_succ]

private noncomputable def weight {s : ℕ} (a : Fin (s+1)) : P s := Fin.cases 1 X a

private theorem weight_bound {s : ℕ} (a : Fin (s+1)) : Majorized (weight a) 1 := by
  refine Fin.cases ?_ (fun b => ?_) a
  · exact PolynomialBounds.one
  · exact variable_bound b

private theorem gap_expansion {s : ℕ} (axes : Fin s ↪ Fin 13) :
    sectionGap axes =
      ∑ a : Fin (s+1), weight a • ((C : ℤ →+* P s) ∘ direction (label axes a)) := by
  funext i
  simp [sectionGap, Finset.sum_apply, Fin.sum_univ_succ, weight, direction, e, ordinary]

private def hessianLinear (R : Type*) [CommRing R] : Vec R →ₗ[R] Mat R :=
  { toFun := hessian
    map_add' := hessian_add
    map_smul' := hessian_smul }

private theorem hessian_sum {R α : Type*} [CommRing R] [Fintype α] (v : α → Vec R) :
    hessian (∑ a, v a) = ∑ a, hessian (v a) :=
  map_sum (hessianLinear R) v Finset.univ

private theorem polar_sum_left {R α : Type*} [CommRing R] [Fintype α]
    (f : α → Vec R) (y z : Vec R) :
    polar (∑ i, f i) y z = ∑ i, polar (f i) y z := by
  simp only [polar, sum_dotProduct]

private theorem polar_sum_middle {R α : Type*} [CommRing R] [Fintype α]
    (x : Vec R) (f : α → Vec R) (z : Vec R) :
    polar x (∑ i, f i) z = ∑ i, polar x (f i) z := by
  simp only [polar, hessian_sum, Matrix.sum_mulVec, dotProduct_sum]

private theorem polar_sum_right {R α : Type*} [CommRing R] [Fintype α]
    (x y : Vec R) (f : α → Vec R) :
    polar x y (∑ i, f i) = ∑ i, polar x y (f i) := by
  simp only [polar, Matrix.mulVec_sum, dotProduct_sum]

private theorem polar_smul_left {R : Type*} [CommRing R] (c : R) (x y z : Vec R) :
    polar (c • x) y z = c * polar x y z := by
  simp only [polar, smul_dotProduct, smul_eq_mul]

private theorem polar_smul_middle {R : Type*} [CommRing R] (c : R) (x y z : Vec R) :
    polar x (c • y) z = c * polar x y z := by
  simp only [polar, hessian_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

private theorem polar_smul_right {R : Type*} [CommRing R] (c : R) (x y z : Vec R) :
    polar x y (c • z) = c * polar x y z := by
  simp only [polar, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

private theorem polar_weighted_two {R α : Type*} [CommRing R] [Fintype α]
    (w : α → R) (v : α → Vec R) (y : Vec R) :
    polar (∑ a, w a • v a) y (∑ b, w b • v b) =
      ∑ a, ∑ b, w a * (w b * polar (v a) y (v b)) := by
  rw [polar_sum_left]
  apply Finset.sum_congr rfl
  intro a _
  rw [polar_sum_right]
  apply Finset.sum_congr rfl
  intro b _
  rw [polar_smul_left, polar_smul_right]

private theorem polar_weighted_three {R α : Type*} [CommRing R] [Fintype α]
    (w : α → R) (v : α → Vec R) :
    polar (∑ a, w a • v a) (∑ b, w b • v b) (∑ c, w c • v c) =
      ∑ a, ∑ b, ∑ c, w a * (w b * (w c * polar (v a) (v b) (v c))) := by
  rw [polar_sum_left]
  apply Finset.sum_congr rfl
  intro a _
  rw [polar_sum_middle]
  apply Finset.sum_congr rfl
  intro b _
  rw [polar_sum_right]
  apply Finset.sum_congr rfl
  intro c _
  rw [polar_smul_left, polar_smul_middle, polar_smul_right]

private theorem quadratic_section {s : ℕ} (data : Bounds) (axes : Fin s ↪ Fin 13) :
    Majorized (quadratic (sectionGap axes)) 56 := by
  let v (a : Fin (s+1)) := direction (label axes a)
  have hon : (C : ℤ →+* P s) ∘ ones = ones := by funext j; simp [ones]
  have hexp : quadratic (sectionGap axes) =
      ∑ a, ∑ b, weight a * (weight b * (C (polar (v a) ones (v b)) : P s)) := by
    rw [quadratic, gap_expansion, polar_weighted_two]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [SpectralEliminant.map_polar, hon]
  rw [hexp]
  have hterm (a b : Fin (s+1)) :
      Majorized (weight a * (weight b * (C (polar (v a) ones (v b)) : P s)))
        (polar (v a) ones (v b)).natAbs := by
    simpa using PolynomialBounds.mul (weight_bound a)
      (PolynomialBounds.mul (weight_bound b) (intConstant (polar (v a) ones (v b))))
  apply mono (PolynomialBounds.sum Finset.univ _ _ (fun a _ =>
    PolynomialBounds.sum Finset.univ _ _ (fun b _ => hterm a b)))
  calc
    _ ≤ ∑ a : Fin (s+1), quadraticMass (label axes a) :=
      Finset.sum_le_sum fun a _ => sum_embedding (label axes)
        (fun b => (polar (v a) ones (direction b)).natAbs)
    _ ≤ _ := (sum_embedding (label axes) quadraticMass).trans_eq data.quadratic

private theorem cubic_section {s : ℕ} (data : Bounds) (axes : Fin s ↪ Fin 13) :
    Majorized (cubic (sectionGap axes)) 516 := by
  let v (a : Fin (s+1)) := direction (label axes a)
  have hexp : cubic (sectionGap axes) =
      ∑ a, ∑ b, ∑ c, weight a * (weight b * (weight c * (C (polar (v a) (v b) (v c)) : P s))) := by
    rw [cubic, gap_expansion, polar_weighted_three]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro c _
    rw [SpectralEliminant.map_polar]
  rw [hexp]
  have hterm (a b c : Fin (s+1)) :
      Majorized (weight a * (weight b * (weight c * (C (polar (v a) (v b) (v c)) : P s))))
        (polar (v a) (v b) (v c)).natAbs := by
    simpa using PolynomialBounds.mul (weight_bound a) (PolynomialBounds.mul (weight_bound b)
      (PolynomialBounds.mul (weight_bound c) (intConstant (polar (v a) (v b) (v c)))))
  apply mono (PolynomialBounds.sum Finset.univ _ _ (fun a _ =>
    PolynomialBounds.sum Finset.univ _ _ (fun b _ =>
      PolynomialBounds.sum Finset.univ _ _ (fun c _ => hterm a b c))))
  calc
    _ ≤ ∑ a : Fin (s+1), cubicMass (label axes a) := by
      apply Finset.sum_le_sum
      intro a _
      calc
        _ ≤ ∑ b : Fin (s+1), ∑ c : Fin 14,
              (polar (v a) (v b) (direction c)).natAbs :=
          Finset.sum_le_sum fun b _ => sum_embedding (label axes)
            (fun c => (polar (v a) (v b) (direction c)).natAbs)
        _ ≤ _ := sum_embedding (label axes)
          (fun b => ∑ c : Fin 14, (polar (v a) (direction b) (direction c)).natAbs)
    _ ≤ _ := (sum_embedding (label axes) cubicMass).trans_eq data.cubic

private theorem gap_affine {s : ℕ} (axes : Fin s ↪ Fin 13) :
    sectionGap axes = ((C : ℤ →+* P s) ∘ e) +
      ∑ a : Fin s, (X a : P s) • ((C : ℤ →+* P s) ∘ ordinary (axes a)) := by
  funext i
  simp [sectionGap, Finset.sum_apply, e, ordinary]

private theorem bound_affine {s : ℕ} (axes : Fin s ↪ Fin 13) (c : ℤ) (b : Fin 13 → ℤ) :
    Majorized (C c + ∑ a : Fin s, X a * C (b (axes a))) (c.natAbs + ∑ a, (b a).natAbs) := by
  apply PolynomialBounds.add (intConstant c)
  have h (a : Fin s) : Majorized (X a * C (b (axes a))) (b (axes a)).natAbs := by
    simpa using PolynomialBounds.mul (variable_bound a) (intConstant (b (axes a)))
  exact mono (PolynomialBounds.sum Finset.univ _ _ (fun i _ => h i)) (sum_embedding axes (fun a => (b a).natAbs))

private theorem hessian_sub {R : Type*} [CommRing R] (x y : Vec R) :
    hessian (x-y) = hessian x - hessian y :=
  (hessianLinear R).map_sub x y

private theorem height_section_entry {s : ℕ} (axes : Fin s ↪ Fin 13) (m : ℤ) (i j : Fin 14) :
    Majorized (hessian (((C m : P s) • (ones : Vec (P s))) - sectionGap axes) i j) (heightEntry m i j) := by
  rw [gap_affine, sub_add_eq_sub_sub, hessian_sub, hessian_sum]
  have hbase : (C m : P s) • (ones : Vec (P s)) - ((C : ℤ →+* P s) ∘ e) =
      (C : ℤ →+* P s) ∘ (m • (ones : Vec ℤ) - e) := by
    funext k
    change ((C m : P s) * 1 - C (e k)) = C (m * 1 - e k)
    rw [map_sub, map_mul, map_one]
  rw [hbase, ← SpectralEliminant.map_hessian]
  simp only [Matrix.sub_apply, Matrix.map_apply, hessian_smul, Matrix.sum_apply,
    ← SpectralEliminant.map_hessian, Matrix.smul_apply, smul_eq_mul]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp only [← mul_neg, ← map_neg]
  simpa only [heightEntry, Int.natAbs_neg] using
    (bound_affine axes ((hessian (m • ones - e)) i j) (fun a => -hessian (ordinary a) i j))

private def middle (i : Fin 9) : Fin 14 := ⟨i.val + 4, by omega⟩

private theorem compression_eq {R : Type*} [CommRing R] (x : Vec R) :
    compression x = ((basis : Mat R)ᵀ * hessian x * basis).submatrix middle middle := rfl

private def compressionLinear (R : Type*) [CommRing R] : Vec R →ₗ[R] Compressed R where
  toFun := compression
  map_add' x y := by
    simp only [compression_eq, hessian_add, Matrix.mul_add, Matrix.add_mul]
    rfl
  map_smul' r x := by
    change compression (r • x) = r • compression x
    simp only [compression_eq, hessian_smul, Matrix.mul_smul, Matrix.smul_mul]
    rfl

private theorem compression_map {s : ℕ} (v : Vec ℤ) :
    (compression v).map (C : ℤ →+* P s) = compression (C ∘ v) := by
  have hb : (basis : Mat ℤ).map (C : ℤ →+* P s) = basis := by
    ext i j
    simp only [basis, Matrix.map_apply, Int.coe_castRingHom, map_intCast]
  simp only [compression_eq, ← Matrix.submatrix_map, Matrix.map_mul, Matrix.transpose_map, hb,
    SpectralEliminant.map_hessian]

private theorem compression_section_entry {s : ℕ} (axes : Fin s ↪ Fin 13) (i j : Fin 9) :
    Majorized (compression (sectionGap axes) i j) (compressionEntry i j) := by
  have h := congrArg (fun X : Compressed (P s) => X i j)
    (congrArg (compressionLinear (P s)) (gap_affine axes))
  simp only [map_add, map_sum, map_smul] at h
  change compression (sectionGap axes) i j =
    ((compression ((C : ℤ →+* P s) ∘ e) +
    ∑ a : Fin s, (X a : P s) • compression ((C : ℤ →+* P s) ∘ ordinary (axes a))) :
      Compressed (P s)) i j at h
  rw [h]
  simpa only [← compression_map, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.map_apply, compressionEntry] using
    bound_affine axes (compression e i j) (fun a => compression (ordinary a) i j)

private noncomputable def heightValue {s : ℕ} (v : Vec (P s)) (m : ℤ) : P s :=
  (pencil v).det.eval (C m)

private theorem height_section {s : ℕ} (data : Bounds) (axes : Fin s ↪ Fin 13) (m : Fin 4) :
    Majorized (heightValue (sectionGap axes) (heights m)) (heightBounds m) := by
  rw [heightValue, determinant_eval]
  exact mono (determinant_column_sums _ _ (height_section_entry axes (heights m))) (data.height m)

private theorem compression_section {s : ℕ} (data : Bounds) (axes : Fin s ↪ Fin 13) :
    Majorized (compression (sectionGap axes)).det compressionBound :=
  mono (determinant_column_sums _ _ (compression_section_entry axes)) data.compression

private theorem eval_cubic {R : Type*} [CommRing R] (p : Polynomial R) (hd : p.natDegree ≤ 3) (x : R) :
    p.eval x = p.coeff 0 + p.coeff 1*x + p.coeff 2*x^2 + p.coeff 3*x^3 := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_iff.mpr hd)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, mul_one]

private theorem height_coeffs {s : ℕ} (g : Vec (P s)) (m : ℤ) :
    heightValue g m = (pencil g).det.coeff 0 + (pencil g).det.coeff 1 * C m +
      (pencil g).det.coeff 2 * C m ^ 2 + (pencil g).det.coeff 3 * C m ^ 3 :=
  eval_cubic _ (determinant_degree g) (C m)

private theorem six_eliminant {s : ℕ} (g : Vec (P s)) :
    6 * eliminant g =
      162 * (quadratic g)^2 * heightValue g 0 +
      9 * cubic g * quadratic g *
        (6*heightValue g 1 - 2*heightValue g (-1) - 3*heightValue g 0 - heightValue g 2) +
      9 * (cubic g)^2 * (heightValue g 1 + heightValue g (-1) - 2*heightValue g 0) +
      6 * (cubic g)^3 * (compression g).det := by
  simp only [eliminant, height_coeffs, map_zero, map_one, map_neg, map_ofNat]
  ring

private theorem scalar {s : ℕ} (n : ℕ) : Majorized (n : P s) n := by
  simpa using natConstant (ι := Fin s) n

private theorem eliminant_coeff_bound_of_data {s : ℕ} (data : Bounds) (axes : Fin s ↪ Fin 13) (u : Fin s →₀ ℕ) :
    |coeff u (eliminant (sectionGap axes))| ≤ (2 : ℤ)^95 := by
  let g := sectionGap axes
  have hk := quadratic_section data axes
  have hc := cubic_section data axes
  have h₀ := height_section data axes 0
  have h₁ := height_section data axes 1
  have hm := height_section data axes 2
  have h₂ := height_section data axes 3
  have hd₁ := PolynomialBounds.sub (PolynomialBounds.sub (PolynomialBounds.sub
    (PolynomialBounds.mul (scalar 6) h₁) (PolynomialBounds.mul (scalar 2) hm))
    (PolynomialBounds.mul (scalar 3) h₀)) h₂
  have hd₂ := PolynomialBounds.sub (PolynomialBounds.add h₁ hm) (PolynomialBounds.mul (scalar 2) h₀)
  have a := PolynomialBounds.mul (PolynomialBounds.mul (scalar 162) (PolynomialBounds.pow hk 2)) h₀
  have b := PolynomialBounds.mul (PolynomialBounds.mul (PolynomialBounds.mul (scalar 9) hc) hk) hd₁
  have c := PolynomialBounds.mul (PolynomialBounds.mul (scalar 9) (PolynomialBounds.pow hc 2)) hd₂
  have d := PolynomialBounds.mul (PolynomialBounds.mul (scalar 6) (PolynomialBounds.pow hc 3))
    (compression_section data axes)
  have h : Majorized (6 * eliminant g) (6 * 2^95) := by
    rw [six_eliminant]
    exact mono (PolynomialBounds.add (PolynomialBounds.add (PolynomialBounds.add a b) c) d) (by decide +kernel)
  have hu := abs_coeff_le h u
  have hC : (6 : P s) = C (6 : ℤ) := by norm_num
  rw [hC, coeff_C_mul, abs_mul] at hu
  norm_num at hu
  change |coeff u (eliminant g)| ≤ _
  omega

/-- An injective ordinary section has coefficient absolute values at most `2^95`. -/
theorem eliminant_coeff_bound {s : ℕ} (axes : Fin s ↪ Fin 13) (u : Fin s →₀ ℕ) :
    |coeff u (eliminant (sectionGap axes))| ≤ (2 : ℤ)^95 :=
  eliminant_coeff_bound_of_data SharpSectionBoundData.checked axes u

/-- A section with a sparse signed factor fits the radix-`2^97` coefficient test. -/
theorem difference_bound {s : ℕ} (axes : Fin s ↪ Fin 13) (q : MvPolynomial (Fin s) ℤ)
    (hq : Majorized q (2^16)) (u : Fin s →₀ ℕ) :
    |coeff u (eliminant (sectionGap axes)) -
      coeff u (-(432 : MvPolynomial (Fin s) ℤ) * q^2)| < (2 : ℤ)^97 := by
  have hC : -(432 : P s) = C (-432 : ℤ) := by norm_num
  have hs : Majorized (-(432 : P s) * q^2) (432*(2^16)^2) := by
    rw [hC]
    exact PolynomialBounds.mul (intConstant (-432 : ℤ)) (PolynomialBounds.pow hq 2)
  exact (abs_sub _ _).trans_lt ((add_le_add (eliminant_coeff_bound axes u)
    (abs_coeff_le hs u)).trans_lt (by decide +kernel))

end OMA.MDO4.SharpSectionBound
