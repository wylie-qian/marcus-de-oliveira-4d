import MDO4.CompactSectionPolarMass
import MDO4.KroneckerBases
import MDO4.ReducedHeightValue
import MDO4.SectionPolynomial
import MDO4.SpectralCoefficientBound

/-! Exact degree-box recovery and a verified coefficient bound for compact section checks. -/


/- Coefficient bounds for affine determinants after integral row and column changes. -/

namespace OMA.MDO4.CompactSectionNorm

open MvPolynomial Matrix PolynomialBounds
open scoped BigOperators Matrix

set_option maxHeartbeats 800000

private abbrev P (s : ℕ) := MvPolynomial (Fin s) ℤ

/-- The matrix pencil built from a constant matrix and the selected ordinary directions. -/
noncomputable def affine {n s : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (B : Fin 13 → Matrix (Fin n) (Fin n) ℤ) (axes : Fin s ↪ Fin 13) :
    Matrix (Fin n) (Fin n) (P s) :=
  A.map (C : ℤ →+* P s) + ∑ i : Fin s, (X i : P s) • (B (axes i)).map (C : ℤ →+* P s)

/-- The sum over columns of the entry majorants, multiplied across columns. -/
def bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (B : Fin 13 → Matrix (Fin n) (Fin n) ℤ) : ℕ :=
  ∏ j : Fin n, ∑ i : Fin n, ((A i j).natAbs + ∑ a : Fin 13, (B a i j).natAbs)

private theorem sum_embedding {α β : Type*} [Fintype α] [Fintype β] (e : α ↪ β) (b : β → ℕ) :
    (∑ i, b (e i)) ≤ ∑ j, b j := by
  classical
  rw [← Finset.sum_map]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)

private theorem determinant_column_sums {ι α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α (MvPolynomial ι ℤ)) (b : α → α → ℕ) (hb : ∀ i j, Majorized (A i j) (b i j)) :
    Majorized A.det (∏ j, ∑ i, b i j) := by
  classical
  rw [Matrix.det_apply]
  have h (σ : Equiv.Perm α) : Majorized (∏ i, A (σ i) i) (∏ i, b (σ i) i) :=
    PolynomialBounds.prod Finset.univ _ _ (fun i _ => hb _ _)
  have hs (σ : Equiv.Perm α) :
      Majorized (Equiv.Perm.sign σ • ∏ i, A (σ i) i) (∏ i, b (σ i) i) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he | he
    · simpa [he] using h σ
    · simpa [he] using PolynomialBounds.neg (h σ)
  apply mono (PolynomialBounds.sum Finset.univ _ _ (fun σ _ => hs σ))
  rw [Fintype.prod_sum (fun j i => b i j)]
  let emb : Equiv.Perm α ↪ (α → α) := ⟨fun σ => σ, Equiv.coe_fn_injective⟩
  exact sum_embedding emb (fun u => ∏ j, b (u j) j)

private theorem entry_majorized {n s : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (B : Fin 13 → Matrix (Fin n) (Fin n) ℤ) (axes : Fin s ↪ Fin 13) (i j : Fin n) :
    Majorized (affine A B axes i j) ((A i j).natAbs + ∑ a : Fin 13, (B a i j).natAbs) := by
  have h (l : Fin s) : Majorized (X l * C (B (axes l) i j)) (B (axes l) i j).natAbs := by
    simpa only [one_mul] using PolynomialBounds.mul (variable_bound l) (intConstant (B (axes l) i j))
  simp only [affine,Matrix.add_apply,Matrix.map_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact PolynomialBounds.add (intConstant (A i j)) (mono
    (PolynomialBounds.sum Finset.univ _ _ (fun a _ => h a))
    (sum_embedding axes (fun a => (B a i j).natAbs)))

private theorem transform_affine {n s : ℕ} (L R A : Matrix (Fin n) (Fin n) ℤ)
    (B : Fin 13 → Matrix (Fin n) (Fin n) ℤ) (axes : Fin s ↪ Fin 13) :
    (L.map C) * affine A B axes * (R.map C) =
      affine (L*A*R) (fun a => L*B a*R) axes := by
  simp only [affine,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sum,Matrix.sum_mul,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.map_mul]

/-- Unimodular transformations can lower the coefficient mass bound without changing the determinant. -/
theorem determinant_bound {n s : ℕ} (L R A : Matrix (Fin n) (Fin n) ℤ)
    (B : Fin 13 → Matrix (Fin n) (Fin n) ℤ) (axes : Fin s ↪ Fin 13)
    (hL : L.det = 1) (hR : R.det = 1) :
    Majorized (affine A B axes).det (bound (L*A*R) (fun a => L*B a*R)) := by
  let f : ℤ →+* P s := C
  have hleft : (L.map f).det = 1 := by
    simpa only [RingHom.mapMatrix_apply,hL,map_one] using (f.map_det L).symm
  have hright : (R.map f).det = 1 := by
    simpa only [RingHom.mapMatrix_apply,hR,map_one] using (f.map_det R).symm
  have hd := congrArg Matrix.det (transform_affine L R A B axes)
  change ((L.map f)*affine A B axes*(R.map f)).det = _ at hd
  rw [Matrix.det_mul,Matrix.det_mul,hleft,hright,one_mul,mul_one] at hd
  rw [hd]
  exact determinant_column_sums _ _
    (entry_majorized (L*A*R) (fun a => L*B a*R) axes)

end OMA.MDO4.CompactSectionNorm

/- Integral row and column changes that certify the smaller coefficient bound. -/

namespace OMA.MDO4.CompactSectionNormSharedData

open Matrix MvPolynomial CompactSectionPolarMass
open SpectralMatching (hessian)
open SpectralCubic (ones)
open scoped BigOperators Matrix

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

private def decode {n : ℕ} (row : Fin n → ℕ) : Mat n := Matrix.of fun i j =>
  (((row i >>> (2*j.val)) % 4 : ℕ) : ℤ)-1

def heightBase (m : Fin 4) : Mat 14 := hessian (heights m • ones - e)
def heightAxis (a : Fin 13) : Mat 14 := -hessian (ordinary a)

private abbrev slot (i : Fin 9) : Fin 14 := Fin.castLE (by decide : 9 ≤ 14) i

def compressionBase : Mat 9 := (ReducedHeightData.matrices 1).submatrix slot slot
def compressionAxis (a : Fin 13) : Mat 9 :=
  (ReducedHeightData.matrices a.succ.succ).submatrix slot slot

private def leftData : Fin 14 → ℕ := ![106255702, 89478490, 89478502, 89478548, 156587605, 89479510, 89483610, 89560405, 89544021, 89740629, 111498581, 93672789, 106255701, 156587349]
private def rightData : Fin 14 → ℕ := ![89483626, 89482585, 89478501, 89478549, 89478741, 89483605, 89482581, 89429333, 89494869, 89740629, 90527061, 94721429, 107238806, 156587605]
private def compLeft : Fin 9 → ℕ := ![87382, 87386, 173733, 87701, 87637, 88741, 173397, 169301, 154266]
private def compRight : Fin 9 → ℕ := ![152922, 152921, 88421, 154021, 154277, 153941, 91493, 107877, 173413]
private def axisColumnData : Fin 14 → ℕ := ![9, 15, 7, 17, 14, 15, 13, 10, 17, 13, 17, 7, 13, 20]
private def heightColumnData : Fin 4 → Fin 14 → ℕ := ![![0, 3, 0, 1, 2, 3, 0, 2, 2, 2, 1, 1, 2, 4], ![5, 3, 5, 1, 4, 3, 3, 4, 5, 1, 1, 3, 5, 4], ![5, 3, 5, 1, 4, 3, 3, 4, 5, 5, 1, 5, 5, 4], ![10, 3, 10, 1, 6, 3, 6, 6, 8, 4, 1, 7, 8, 4]]
private def compColumnData : Fin 9 → ℕ := ![12, 14, 10, 14, 12, 16, 12, 14, 16]
def heightProducts : Fin 4 → ℕ := ![13549163972198400, 94613757162946560, 145975511051403264, 618220816238592000]
def compressionProduct : ℕ := 12138577920

private def L : Mat 14 := decode leftData
private def R : Mat 14 := decode rightData
private def LC : Mat 9 := decode compLeft
private def RC : Mat 9 := decode compRight

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem det_L : L.det = 1 := by
  rw [← ExactDeterminant.evaluateFast_eq_det]
  decide +kernel

private theorem det_R : R.det = 1 := by
  rw [← ExactDeterminant.evaluateFast_eq_det]
  decide +kernel

private theorem det_LC : LC.det = 1 := by rw [← ExactDeterminant.evaluateFast_eq_det]; decide +kernel
private theorem det_RC : RC.det = 1 := by rw [← ExactDeterminant.evaluateFast_eq_det]; decide +kernel

private def sparseEntry {n : ℕ} (L A R : Mat n) (i j : Fin n) : ℤ :=
  ∑ k : Fin n, if R k j = 0 then 0 else
    (∑ l : Fin n, if L i l = 0 then 0 else L i l * A l k) * R k j

private theorem sparseEntry_eq {n : ℕ} (L A R : Mat n) (i j : Fin n) :
    sparseEntry L A R i j = (L * A * R) i j := by
  simp only [sparseEntry,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : R k j = 0
  · simp only [hk,if_true,mul_zero]
  · rw [if_neg hk]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    by_cases hl : L i l = 0
    · simp only [hl,if_true,zero_mul]
    · rw [if_neg hl]

private def columnMass {n : ℕ} (L R A : Mat n) (B : Fin 13 → Mat n) (j : Fin n) : ℕ :=
  ∑ i : Fin n, ((sparseEntry L A R i j).natAbs
    + ∑ a : Fin 13, (sparseEntry L (B a) R i j).natAbs)

private theorem bound_eq {n : ℕ} (L R A : Mat n) (B : Fin 13 → Mat n) :
    CompactSectionNorm.bound (L*A*R) (fun a => L*B a*R) =
      ∏ j : Fin n, columnMass L R A B j := by
  simp only [CompactSectionNorm.bound,columnMass,sparseEntry_eq]

private def heightColumn (m : Fin 4) (j : Fin 14) : ℕ :=
  ∑ i : Fin 14, (sparseEntry L (heightBase m) R i j).natAbs

private def axisColumn (j : Fin 14) : ℕ :=
  ∑ i : Fin 14, ∑ a : Fin 13, (sparseEntry L (heightAxis a) R i j).natAbs

private theorem columnMass_eq (m : Fin 4) (j : Fin 14) :
    columnMass L R (heightBase m) heightAxis j = heightColumn m j + axisColumn j := by
  simp only [columnMass,heightColumn,axisColumn,Finset.sum_add_distrib]

private def compColumn (j : Fin 9) : ℕ :=
  columnMass LC RC compressionBase compressionAxis j

private theorem heightColumn_checked (m : Fin 4) (j : Fin 14) :
    heightColumn m j = heightColumnData m j := by
  fin_cases m <;> fin_cases j <;> decide +kernel

private theorem axisColumn_checked (j : Fin 14) : axisColumn j = axisColumnData j := by
  fin_cases j <;> decide +kernel

private theorem compColumn_checked (j : Fin 9) :
    compColumn j = compColumnData j := by
  fin_cases j <;> decide +kernel

theorem majorized_height {s : ℕ} (m : Fin 4) (axes : Fin s ↪ Fin 13) :
    PolynomialBounds.Majorized
      (CompactSectionNorm.affine (heightBase m) heightAxis axes).det (heightProducts m) := by
  have h := CompactSectionNorm.determinant_bound L R (heightBase m) heightAxis axes det_L det_R
  rw [bound_eq] at h
  simp_rw [columnMass_eq,heightColumn_checked,axisColumn_checked] at h
  have hd : (∏ j : Fin 14, (heightColumnData m j + axisColumnData j)) = heightProducts m := by
    fin_cases m <;> decide +kernel
  rwa [hd] at h

theorem majorized_compression {s : ℕ} (axes : Fin s ↪ Fin 13) :
    PolynomialBounds.Majorized
      (CompactSectionNorm.affine compressionBase compressionAxis axes).det compressionProduct := by
  have h := CompactSectionNorm.determinant_bound LC RC compressionBase compressionAxis axes det_LC det_RC
  rw [bound_eq] at h
  change PolynomialBounds.Majorized _ (∏ j : Fin 9, compColumn j) at h
  simp_rw [compColumn_checked] at h
  have hd : (∏ j : Fin 9, compColumnData j) = compressionProduct := by decide +kernel
  rwa [hd] at h

end OMA.MDO4.CompactSectionNormSharedData

/- Use transformed determinant bounds in the matching eliminant. -/

namespace OMA.MDO4.CompactSectionNormShared

open Matrix MvPolynomial PolynomialBounds SpectralMatching SpectralCubic SpectralHeight SpectralEliminant
open scoped BigOperators Matrix
open CompactSectionPolarMass (e ordinary heights)
open SpectralCoefficientBound (sectionGap)
open CompactSectionNormSharedData (heightProducts compressionProduct heightBase heightAxis compressionBase compressionAxis)

private abbrev P (s : ℕ) := MvPolynomial (Fin s) ℤ
private abbrev Vec (R : Type*) := Fin 14 → R
private abbrev Mat (R : Type*) := Matrix (Fin 14) (Fin 14) R
private abbrev Compressed (R : Type*) := Matrix (Fin 9) (Fin 9) R

private theorem gap_affine {s : ℕ} (axes : Fin s ↪ Fin 13) :
    sectionGap axes = ((C : ℤ →+* P s) ∘ e) +
      ∑ a : Fin s, (X a : P s) • ((C : ℤ →+* P s) ∘ ordinary (axes a)) := by
  funext i
  simp [sectionGap,Finset.sum_apply,e,ordinary]

private def hessianLinear (R : Type*) [CommRing R] : Vec R →ₗ[R] Mat R where
  toFun := hessian
  map_add' := hessian_add
  map_smul' := hessian_smul

private theorem hessian_sum {R α : Type*} [CommRing R] [Fintype α] (v : α → Vec R) :
    hessian (∑ a, v a) = ∑ a, hessian (v a) :=
  map_sum (hessianLinear R) v Finset.univ

private theorem hessian_sub {R : Type*} [CommRing R] (x y : Vec R) :
    hessian (x-y) = hessian x - hessian y :=
  (hessianLinear R).map_sub x y

private theorem height_eq {s : ℕ} (axes : Fin s ↪ Fin 13) (m : Fin 4) :
    hessian ((C (heights m) : P s) • (ones : Vec (P s)) - sectionGap axes) =
      CompactSectionNorm.affine (heightBase m) heightAxis axes := by
  rw [gap_affine,sub_add_eq_sub_sub,hessian_sub,hessian_sum]
  have hbase : (C (heights m) : P s) • (ones : Vec (P s)) - ((C : ℤ →+* P s) ∘ e) =
      (C : ℤ →+* P s) ∘ (heights m • (ones : Vec ℤ) - e) := by
    funext k
    change ((C (heights m) : P s) * 1 - C (e k)) = C (heights m * 1 - e k)
    rw [map_sub,map_mul,map_one]
  rw [hbase,← SpectralEliminant.map_hessian]
  simp only [hessian_smul,← SpectralEliminant.map_hessian,CompactSectionNorm.affine,
    heightBase,heightAxis,sub_eq_add_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  ext i j
  simp only [Matrix.neg_apply,Matrix.smul_apply,Matrix.map_apply,map_neg,smul_neg]

private def middle (i : Fin 9) : Fin 14 := ⟨i.val+4,by omega⟩

private theorem compression_eq {R : Type*} [CommRing R] (x : Vec R) :
    compression x = ((basis : Mat R)ᵀ*hessian x*basis).submatrix middle middle := rfl

private def compressionLinear (R : Type*) [CommRing R] : Vec R →ₗ[R] Compressed R where
  toFun := compression
  map_add' x y := by
    simp only [compression_eq,hessian_add,Matrix.mul_add,Matrix.add_mul]
    rfl
  map_smul' r x := by
    change compression (r • x) = r • compression x
    simp only [compression_eq,hessian_smul,Matrix.mul_smul,Matrix.smul_mul]
    rfl

private theorem compression_map {s : ℕ} (v : Vec ℤ) :
    (compression v).map (C : ℤ →+* P s) = compression (C ∘ v) := by
  have hb : (basis : Mat ℤ).map (C : ℤ →+* P s) = basis := by
    ext i j
    simp only [basis,Matrix.map_apply,Int.coe_castRingHom,map_intCast]
  simp only [compression_eq,← Matrix.submatrix_map,Matrix.map_mul,Matrix.transpose_map,hb,
    SpectralEliminant.map_hessian]

private theorem compression_base_eq : compression e = compressionBase := by
  ext i j
  exact ReducedHeightValue.compression_reference i j

private theorem compression_axis_eq (a : Fin 13) : compression (ordinary a) = compressionAxis a := by
  ext i j
  exact ReducedHeightValue.compression_ordinary a i j

private theorem compressed_eq {s : ℕ} (axes : Fin s ↪ Fin 13) :
    compression (sectionGap axes) = CompactSectionNorm.affine compressionBase compressionAxis axes := by
  have h := congrArg (compressionLinear (P s)) (gap_affine axes)
  simp only [map_add,map_sum,map_smul] at h
  change compression (sectionGap axes) = compression ((C : ℤ →+* P s) ∘ e) +
    ∑ a : Fin s, (X a : P s) • compression ((C : ℤ →+* P s) ∘ ordinary (axes a)) at h
  simpa only [← compression_map,compression_base_eq,compression_axis_eq,CompactSectionNorm.affine] using h

private noncomputable def heightValue {s : ℕ} (v : Vec (P s)) (m : ℤ) : P s :=
  (pencil v).det.eval (C m)

private theorem height_section {s : ℕ} (axes : Fin s ↪ Fin 13) (m : Fin 4) :
    Majorized (heightValue (sectionGap axes) (heights m)) (heightProducts m) := by
  rw [heightValue,determinant_eval,height_eq]
  exact CompactSectionNormSharedData.majorized_height m axes

private theorem comp_section {s : ℕ} (axes : Fin s ↪ Fin 13) :
    Majorized (compression (sectionGap axes)).det compressionProduct := by
  rw [compressed_eq]
  exact CompactSectionNormSharedData.majorized_compression axes

private theorem eval_cubic {R : Type*} [CommRing R] (p : Polynomial R) (hd : p.natDegree ≤ 3) (x : R) :
    p.eval x = p.coeff 0 + p.coeff 1*x + p.coeff 2*x^2 + p.coeff 3*x^3 := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_iff.mpr hd)]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one,mul_one]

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
  simp only [eliminant,height_coeffs,map_zero,map_one,map_neg,map_ofNat]
  ring

private theorem scalar {s : ℕ} (n : ℕ) : Majorized (n : P s) n := by
  simpa using natConstant (ι := Fin s) n

/-- The concrete coefficient bound from the five transformed determinants. -/
def coefficientCap : ℕ := 173876990605754435371008

/-- The bound using the known quadratic and cubic coefficient masses. -/
theorem coefficient_le {s : ℕ} (axes : Fin s ↪ Fin 13)
    (hk : Majorized (quadratic (sectionGap axes)) 56)
    (hc : Majorized (cubic (sectionGap axes)) 516) (u : Fin s →₀ ℕ) :
    |coeff u (eliminant (sectionGap axes))| ≤ (coefficientCap : ℤ) := by
  let g := sectionGap axes
  have h₀ := height_section axes 0
  have h₁ := height_section axes 1
  have hm := height_section axes 2
  have h₂ := height_section axes 3
  have hd₁ := PolynomialBounds.sub (PolynomialBounds.sub (PolynomialBounds.sub
    (PolynomialBounds.mul (scalar 6) h₁) (PolynomialBounds.mul (scalar 2) hm))
    (PolynomialBounds.mul (scalar 3) h₀)) h₂
  have hd₂ := PolynomialBounds.sub (PolynomialBounds.add h₁ hm) (PolynomialBounds.mul (scalar 2) h₀)
  have h1 := PolynomialBounds.mul (PolynomialBounds.mul (scalar 162) (PolynomialBounds.pow hk 2)) h₀
  have h2 := PolynomialBounds.mul (PolynomialBounds.mul (PolynomialBounds.mul (scalar 9) hc) hk) hd₁
  have h3 := PolynomialBounds.mul (PolynomialBounds.mul (scalar 9) (PolynomialBounds.pow hc 2)) hd₂
  have h4 := PolynomialBounds.mul (PolynomialBounds.mul (scalar 6) (PolynomialBounds.pow hc 3)) (comp_section axes)
  have h : Majorized (6 * eliminant g) (6 * coefficientCap) := by
    rw [six_eliminant]
    exact mono (PolynomialBounds.add (PolynomialBounds.add (PolynomialBounds.add h1 h2) h3) h4) (by decide +kernel)
  have hu := abs_coeff_le h u
  have hh : (6 : P s) = C (6 : ℤ) := by norm_num
  rw [hh,coeff_C_mul,abs_mul] at hu
  norm_num at hu
  change |coeff u (eliminant g)| ≤ _
  omega

/-- The two-base coefficient bound for the square comparison. -/
theorem difference_bound {s : ℕ} (axes : Fin s ↪ Fin 13) (q : P s)
    (hk : Majorized (quadratic (sectionGap axes)) 56)
    (hc : Majorized (cubic (sectionGap axes)) 516) (hq : Majorized q (2^16)) (u : Fin s →₀ ℕ) :
    |coeff u (eliminant (sectionGap axes)) - coeff u (-(432 : P s)*q^2)| < (2 : ℤ)^78 := by
  have hC : -(432 : P s) = C (-432 : ℤ) := by norm_num
  have hs : Majorized (-(432 : P s)*q^2) (432*(2^16)^2) := by
    rw [hC]
    exact PolynomialBounds.mul (intConstant (-432 : ℤ)) (PolynomialBounds.pow hq 2)
  exact (abs_sub _ _).trans_lt ((add_le_add (coefficient_le axes hk hc u)
    (abs_coeff_le hs u)).trans_lt (by decide +kernel))

end OMA.MDO4.CompactSectionNormShared

/- Directional quadratic and cubic coefficient mass for the transformed height bound. -/

namespace OMA.MDO4.CompactSectionInvariantMass

open scoped BigOperators Matrix
open Matrix MvPolynomial SpectralMatching SpectralCubic SpectralEliminant
open PolynomialBounds CompactSectionPolarMass
open SpectralCoefficientBound (sectionGap)

private abbrev P (s : ℕ) := MvPolynomial (Fin s) ℤ
private abbrev Vec (R : Type*) := Fin 14 → R
private abbrev Mat (R : Type*) := Matrix (Fin 14) (Fin 14) R

private theorem sum_embedding {α β : Type*} [Fintype α] [Fintype β]
    (emb : α ↪ β) (b : β → ℕ) : (∑ i, b (emb i)) ≤ ∑ j, b j := by
  classical
  calc
    _ = ∑ j ∈ (Finset.univ : Finset α).map emb, b j := by rw [Finset.sum_map]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)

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

theorem quadratic_bound {s : ℕ} (axes : Fin s ↪ Fin 13) :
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
    _ ≤ _ := (sum_embedding (label axes) quadraticMass).trans_eq quadratic_eq

theorem cubic_bound {s : ℕ} (axes : Fin s ↪ Fin 13) :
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
    _ ≤ _ := (sum_embedding (label axes) cubicMass).trans_eq cubic_eq

end OMA.MDO4.CompactSectionInvariantMass

/- Exact coefficient recovery from several mixed-radix evaluations. -/

namespace OMA.MDO4.CompactSectionMixedBases

open scoped BigOperators Polynomial

private def address : {s : ℕ} → (Fin s → ℕ) → (Fin s → ℕ) → ℕ
  | 0, _, _ => 0
  | _s+1, d, a => a 0+(d 0+1)*address (d ∘ Fin.succ) (a ∘ Fin.succ)

private theorem address_injective {s : ℕ} (d a b : Fin s → ℕ) (ha : ∀ i, a i ≤ d i)
    (hb : ∀ i, b i ≤ d i) (he : address d a = address d b) : a = b := by
  induction s with
  | zero => funext i; exact Fin.elim0 i
  | succ s ih =>
    simp only [address] at he
    have h0 : a 0 = b 0 := by
      have hh := congrArg (· % (d 0+1)) he
      simpa only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (Nat.lt_succ_of_le (ha 0)),
        Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hb 0))] using hh
    have ht : address (d ∘ Fin.succ) (a ∘ Fin.succ) = address (d ∘ Fin.succ) (b ∘ Fin.succ) := by
      rw [h0] at he
      exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) (Nat.add_left_cancel he)
    have ih' := ih (d ∘ Fin.succ) (a ∘ Fin.succ) (b ∘ Fin.succ) (fun i => ha i.succ) (fun i => hb i.succ) ht
    funext i
    exact Fin.cases h0 (fun j => congrFun ih' j) i

private theorem address_zero {s : ℕ} (d : Fin s → ℕ) : address d (fun _ => 0) = 0 := by
  induction s with
  | zero => rfl
  | succ s ih => simp [address,Function.comp_def,ih]

/-- The weight of a coordinate is the product of the bases of the preceding axes. -/
def place {s : ℕ} (d : Fin s → ℕ) (i : Fin s) : ℕ := address d (fun j => if j = i then 1 else 0)

private theorem place_zero {s : ℕ} (d : Fin (s+1) → ℕ) : place d 0 = 1 := by
  simp [place,address,Function.comp_def,address_zero]

private theorem place_succ {s : ℕ} (d : Fin (s+1) → ℕ) (i : Fin s) :
    place d i.succ = (d 0+1)*place (d ∘ Fin.succ) i := by
  simp [place,address,Function.comp_def,(Fin.succ_ne_zero i).symm]

private theorem address_eq_sum {s : ℕ} (d a : Fin s → ℕ) : address d a = ∑ i, a i*place d i := by
  induction s with
  | zero => simp [address]
  | succ s ih =>
    rw [address,Fin.sum_univ_succ,place_zero,mul_one,ih,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [place_succ]
    simp only [Function.comp_def]
    ring

private noncomputable def encode {s : ℕ} (d : Fin s → ℕ) :
    MvPolynomial (Fin s) ℤ →+* Polynomial ℤ :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.X^(place d i))

private theorem encode_sum {s : ℕ} (d : Fin s → ℕ) (p : MvPolynomial (Fin s) ℤ) :
    encode d p = ∑ a ∈ p.support, Polynomial.monomial (address d a) (p.coeff a) := by
  conv_lhs => rw [p.as_sum,map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [encode,MvPolynomial.eval₂Hom_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [← pow_mul,Finset.prod_pow_eq_pow_sum,address_eq_sum,Nat.mul_comm,
    Polynomial.C_mul_X_pow_eq_monomial]

private theorem eval_encode {s : ℕ} (d : Fin s → ℕ) (p : MvPolynomial (Fin s) ℤ) (b : ℤ) :
    (encode d p).eval b = MvPolynomial.eval (fun i => b^(place d i)) p := by
  rw [encode_sum,Polynomial.eval_finsetSum,MvPolynomial.eval_eq']
  apply Finset.sum_congr rfl
  intro m _
  simp only [Polynomial.eval_monomial,address_eq_sum,← pow_mul,Finset.prod_pow_eq_pow_sum,Nat.mul_comm]

private theorem coeff_encode {s : ℕ} (d : Fin s → ℕ) (p : MvPolynomial (Fin s) ℤ)
    (hd : ∀ i, p.degreeOf i ≤ d i) {m : Fin s →₀ ℕ} (hm : m ∈ p.support) :
    (encode d p).coeff (address d m) = p.coeff m := by
  rw [encode_sum,Polynomial.finsetSum_coeff,Finset.sum_eq_single m]
  · exact Polynomial.coeff_monomial_same _ _
  · intro n hn hnm
    apply Polynomial.coeff_monomial_of_ne
    intro h
    apply hnm
    exact DFunLike.coe_injective (address_injective d n m
      (fun i => MvPolynomial.degreeOf_le_iff.mp (hd i) n hn)
      (fun i => MvPolynomial.degreeOf_le_iff.mp (hd i) m hm) h.symm)
  · intro h; exact (h hm).elim

private theorem coeff_encode_zero {s : ℕ} (d : Fin s → ℕ) (p : MvPolynomial (Fin s) ℤ) (j : ℕ)
    (h : ¬ ∃ m ∈ p.support, address d m = j) : (encode d p).coeff j = 0 := by
  rw [encode_sum,Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro m hm
  exact Polynomial.coeff_monomial_of_ne _ (fun h' => h ⟨m,hm,h'.symm⟩)

private theorem encoded_coeff_bound {s : ℕ} (d : Fin s → ℕ) (p : MvPolynomial (Fin s) ℤ)
    (hd : ∀ i, p.degreeOf i ≤ d i) {b : ℤ} (hb : 0 < b) (hc : ∀ m, |p.coeff m| < b)
    (j : ℕ) : |(encode d p).coeff j| < b := by
  by_cases h : ∃ m ∈ p.support, address d m = j
  · obtain ⟨a,ha,rfl⟩ := h
    rw [coeff_encode d p hd ha]
    exact hc a
  · rw [coeff_encode_zero d p j h,abs_zero]
    exact hb

/-- A mixed-radix box can use the product of several distinct integer bases. -/
theorem eq_of_evaluations {s : ℕ} (d : Fin s → ℕ) (p q : MvPolynomial (Fin s) ℤ)
    (S : Finset ℤ) (hne : 0 ∉ S) (hp : ∀ i, p.degreeOf i ≤ d i) (hq : ∀ i, q.degreeOf i ≤ d i)
    (hc : ∀ m, |p.coeff m-q.coeff m| < ∏ b ∈ S, |b|)
    (he : ∀ b ∈ S, MvPolynomial.eval (fun i => b^(place d i)) p =
      MvPolynomial.eval (fun i => b^(place d i)) q) : p = q := by
  have hdeg (i : Fin s) : (p-q).degreeOf i ≤ d i :=
    (MvPolynomial.degreeOf_sub_le i p q).trans (max_le (hp i) (hq i))
  have hprod : 0 < ∏ b ∈ S, |b| :=
    Finset.prod_pos fun b hb => abs_pos.mpr (ne_of_mem_of_not_mem hb hne)
  have hzero : encode d (p-q) = 0 := by
    apply KroneckerBases.polynomial_eq_zero S hne
    · exact encoded_coeff_bound d (p-q) hdeg hprod (by simpa only [MvPolynomial.coeff_sub] using hc)
    · intro b hb
      rw [eval_encode,map_sub,he b hb,sub_self]
  apply sub_eq_zero.mp
  ext m
  by_cases hm : m ∈ (p-q).support
  · rw [← coeff_encode d (p-q) hdeg hm,hzero,Polynomial.coeff_zero,MvPolynomial.coeff_zero]
  · rw [MvPolynomial.notMem_support_iff.mp hm,MvPolynomial.coeff_zero]

end OMA.MDO4.CompactSectionMixedBases

/- Turn the two small mixed-radix values into one square polynomial identity. -/

namespace OMA.MDO4.CompactSectionMixedSquare

open MvPolynomial SpectralCoefficientBound SpectralEliminant SectionPolynomial
open scoped BigOperators
open CompactSectionMixedBases (place)

private abbrev P (s : ℕ) := MvPolynomial (Fin s) ℤ

private theorem square_degree {s : ℕ} (d : Fin s → ℕ) (l : List (Term s))
    (hd : ∀ t ∈ l, ∀ i, 2*t.powers i ≤ d i) (i : Fin s) :
    (-(432 : P s)*(polynomial l)^2).degreeOf i ≤ d i := by
  have hq : (polynomial l).degreeOf i ≤ d i/2 := by
    apply degreeOf_polynomial_le
    intro t ht
    have he := hd t ht i
    omega
  have hs : ((polynomial l)^2).degreeOf i ≤ d i := by
    exact (degreeOf_pow_le _ _ _).trans ((Nat.mul_le_mul_left 2 hq).trans (by omega))
  have hC : -(432 : P s) = C (-432 : ℤ) := by norm_num
  rw [hC]
  exact (degreeOf_C_mul_le _ _ _).trans hs

def base38 : ℤ := 2^38
def base40 : ℤ := 2^40
private def bases : Finset ℤ := {base38,base40}

private theorem bases_nonzero : 0 ∉ bases := by decide +kernel
private theorem base_product : (∏ b ∈ bases, |b|) = (2:ℤ)^78 := by decide +kernel

/-- Recover the six-dimensional square with two evaluations and the narrower degree box. -/
theorem square_of_two {s : ℕ} (d : Fin s → ℕ) (axes : Fin s → Fin 13) (l : List (Term s))
    (hdE : ∀ i, (eliminant (sectionGap axes)).degreeOf i ≤ d i)
    (hd : ∀ t ∈ l, ∀ i, 2*t.powers i ≤ d i)
    (hc : ∀ m, |coeff m (eliminant (sectionGap axes)) - coeff m (-(432 : P s)*(polynomial l)^2)| <
      (2:ℤ)^78)
    (h38 : let v := fun i => base38^(place d i)
      eliminant (MvPolynomial.eval v ∘ sectionGap axes) = -(432:ℤ)*(value v l)^2)
    (h40 : let v := fun i => base40^(place d i)
      eliminant (MvPolynomial.eval v ∘ sectionGap axes) = -(432:ℤ)*(value v l)^2) :
    eliminant (sectionGap axes) = -(432 : P s)*(polynomial l)^2 := by
  refine CompactSectionMixedBases.eq_of_evaluations d _ _ bases bases_nonzero hdE (square_degree d l hd) ?_ ?_
  · simpa only [base_product] using hc
  · intro b hb
    rw [SpectralEliminant.map_eliminant,map_mul,map_neg,map_ofNat,map_pow,eval_polynomial]
    have hb' : b=base38 ∨ b=base40 := by simpa [bases,Finset.mem_insert,Finset.mem_singleton] using hb
    rcases hb' with (rfl | rfl)
    · exact h38
    · exact h40

end OMA.MDO4.CompactSectionMixedSquare

namespace OMA.MDO4.CompactSectionArithmetic

open MvPolynomial SpectralEliminant SpectralCoefficientBound
open PolynomialBounds (Majorized)

/-- The checked coefficient bound for any ordinary section and its signed factor. -/
theorem section_difference_bound {s : ℕ} (axes : Fin s ↪ Fin 13)
    (q : MvPolynomial (Fin s) ℤ) (hq : Majorized q (2^16)) (u : Fin s →₀ ℕ) :
    |coeff u (eliminant (sectionGap axes)) -
       coeff u (-(432 : MvPolynomial (Fin s) ℤ)*q^2)| < (2 : ℤ)^78 :=
  CompactSectionNormShared.difference_bound axes q
    (CompactSectionInvariantMass.quadratic_bound axes)
    (CompactSectionInvariantMass.cubic_bound axes) hq u

end OMA.MDO4.CompactSectionArithmetic
