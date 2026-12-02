import MDO4.ProjectiveSection
import MDO4.PrincipalSectionPositivity
import MDO4.PrincipalBudget
import MDO4.SectionEmbedding

/-! Positive parameter charts for the projection of a strict budget onto its principal coefficients. -/
namespace OMA.MDO4.PrincipalCharts

open scoped BigOperators
open SectionExpression (Expr)
open FiveChamberCertificate (constant coordinate)
open ProjectiveSection (Chart Represents)
open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg expectation exceptional)
open CanonicalMatrixBudget (canonicalObstruction unitary_principal_product)
open SpectralOrbit (Unitary4)
variable {n : ℕ}

private def addList : List (Expr n) → Expr n
  | [] => constant 0
  | a :: l => .add a (addList l)

private theorem addList_value (l : List (Expr n)) (y : Fin n → ℝ) :
    (addList l).value y = (l.map fun a => a.value y).sum := by
  induction l with
  | nil => simp [addList]
  | cons a l ih => simp [addList, Expr.value, ih]

private def sumVariables (s : Finset (Fin n)) : Expr n :=
  addList (List.ofFn fun i : Fin n => if i ∈ s then coordinate i else constant 0)

@[simp] private theorem sumVariables_value (s : Finset (Fin n)) (y : Fin n → ℝ) :
    (sumVariables s).value y = ∑ i ∈ s, y i := by
  simp only [sumVariables, addList_value, List.map_ofFn, Function.comp_def, List.sum_ofFn]
  have h (i : Fin n) : (if i ∈ s then coordinate i else constant 0).value y =
      (if i ∈ s then y i else 0) := by split <;> simp_all
  simp only [h, Finset.sum_ite_mem, Finset.univ_inter]

def simplex (v : Fin n → Fin n → Bool) : Chart n where
  denominator := .add (constant 1) (sumVariables Finset.univ)
  numerator i := sumVariables (Finset.univ.filter fun j => v j i)

def large (s : Fin n) : Chart n :=
  let a : Expr n := .add (constant 1) (coordinate s)
  let d : Expr n := .mul a (.add (constant 1) (sumVariables (Finset.univ.erase s)))
  ⟨d, fun i => if i = s then .mul a d else coordinate i⟩

private theorem simplex_rep (v : Fin n → Fin n → Bool) (x w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i < 1)
    (hx : ∀ i, x i = ∑ j ∈ Finset.univ.filter (fun j => v j i), w j) :
    ∃ y, (∀ i, 0 ≤ y i) ∧ Represents (simplex v) x y := by
  let δ := 1-∑ i, w i
  have hp : 0 < δ := sub_pos.mpr hs
  let y := fun i => w i / δ
  have hd : (simplex v).denominator.value y = 1/δ := by
    change (constant 1 : Expr n).value y + (sumVariables Finset.univ).value y = _
    simp only [FiveChamberCertificate.constant_value, Int.cast_one, sumVariables_value, y, ← Finset.sum_div]
    field_simp [hp.ne']
    dsimp only [δ]
    ring
  refine ⟨y,fun i => div_nonneg (hw i) hp.le,?_,?_⟩
  · rw [hd]
    positivity
  · intro i
    rw [hd, hx i]
    change (sumVariables (Finset.univ.filter fun j => v j i)).value y = _
    rw [sumVariables_value]
    change (∑ j ∈ Finset.univ.filter (fun j => v j i), w j/δ) = _
    rw [← Finset.sum_div]
    ring

private theorem large_rep (s : Fin n) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (ha : 1 ≤ x s) (hs : x s * (∑ i ∈ Finset.univ.erase s, x i) < 1) :
    ∃ y, (∀ i, 0 ≤ y i) ∧ Represents (large s) x y := by
  let δ := 1-x s*(∑ i ∈ Finset.univ.erase s, x i)
  have hp : 0 < δ := sub_pos.mpr hs
  let y := fun i => if i = s then x s-1 else x s*x i/δ
  have hys : 1+y s = x s := by simp [y]
  have hsum : (∑ i ∈ Finset.univ.erase s, y i) =
      x s*(∑ i ∈ Finset.univ.erase s, x i)/δ := by
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl (fun i hi => if_neg (Finset.mem_erase.mp hi).1)
  have hsum' : 1+(∑ i ∈ Finset.univ.erase s, y i) = 1/δ := by
    rw [hsum]
    field_simp [hp.ne']
    dsimp only [δ]
    ring
  have hd : (large s).denominator.value y = x s/δ := by
    simp only [large, Expr.value, FiveChamberCertificate.constant_value, Int.cast_one,
      FiveChamberCertificate.coordinate_value, sumVariables_value, hys, hsum', div_eq_mul_inv, one_mul]
  refine ⟨y,fun i => ?_,?_,?_⟩
  · dsimp only [y]
    split
    · exact sub_nonneg.mpr ha
    · exact div_nonneg (mul_nonneg (hx s) (hx i)) hp.le
  · rw [hd]
    exact div_pos (zero_lt_one.trans_le ha) hp
  · intro i
    by_cases hi : i = s
    · subst i
      simp only [large, if_true, Expr.value, FiveChamberCertificate.constant_value,
        FiveChamberCertificate.coordinate_value, Int.cast_one, hys]
      ring
    · rw [hd]
      change Expr.value (if i = s then _ else coordinate i) y = _
      rw [if_neg hi, FiveChamberCertificate.coordinate_value]
      simp [y, hi, div_mul_eq_mul_div]

private abbrev v20 : Fin 2 → Fin 2 → Bool := ![![true,false],![true,true]]
private abbrev v21 : Fin 2 → Fin 2 → Bool := ![![false,true],![true,true]]
private abbrev v30 : Fin 3 → Fin 3 → Bool :=
  ![![true,false,false],![true,false,true],![true,true,false]]
private abbrev v31 : Fin 3 → Fin 3 → Bool :=
  ![![false,true,false],![false,true,true],![true,true,false]]
private abbrev v32 : Fin 3 → Fin 3 → Bool :=
  ![![false,false,true],![false,true,true],![true,false,true]]
private abbrev v33 : Fin 3 → Fin 3 → Bool :=
  ![![false,true,true],![true,false,true],![true,true,false]]

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_one Matrix.cons_val_zero

def two : Fin 4 → Chart 2 := ![simplex v20,simplex v21,large 0,large 1]
def three : Fin 7 → Chart 3 := ![simplex v30,simplex v31,simplex v32,simplex v33,large 0,large 1,large 2]

private theorem small_two (x : Fin 2 → ℝ) (hx : ∀ i, 0 ≤ x i) (hs : ∀ i, x i < 1) :
    ∃ c y, (∀ i, 0 ≤ y i) ∧ Represents (two c) x y := by
  let a := x 0
  let b := x 1
  have ha : 0 ≤ a := hx 0
  have hb : 0 ≤ b := hx 1
  have h₁ : a < 1 := hs 0
  have h₂ : b < 1 := hs 1
  rcases le_total b a with h | h
  · refine ⟨0,simplex_rep v20 x ![a-b,b] ?_ ?_ ?_⟩
    · intro i; fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_two]; linarith
    · intro i; fin_cases i <;> norm_num [v20,Finset.sum_filter,Fin.sum_univ_two,a,b]
  · refine ⟨1,simplex_rep v21 x ![b-a,a] ?_ ?_ ?_⟩
    · intro i; fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_two]; linarith
    · intro i; fin_cases i <;> norm_num [v21,Finset.sum_filter,Fin.sum_univ_two,a,b]

private theorem small_three (x : Fin 3 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hs : ∀ i, x i < 1) (hS : ∑ i, x i < 2) :
    ∃ c y, (∀ i, 0 ≤ y i) ∧ Represents (three c) x y := by
  let a := x 0
  let b := x 1
  let c := x 2
  have ha : 0 ≤ a := hx 0
  have hb : 0 ≤ b := hx 1
  have hc : 0 ≤ c := hx 2
  have h₁ : a < 1 := hs 0
  have h₂ : b < 1 := hs 1
  have h₃ : c < 1 := hs 2
  have ht : a+b+c<2 := by simpa [a,b,c,Fin.sum_univ_three] using hS
  by_cases hA : b+c ≤ a
  · refine ⟨0,simplex_rep v30 x ![a-b-c,c,b] ?_ ?_ ?_⟩
    · intro i; fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_three]; linarith
    · intro i; fin_cases i <;> norm_num [v30,Finset.sum_filter,Fin.sum_univ_three,a,b,c] <;> ring_nf <;> rfl
  by_cases hB : a+c ≤ b
  · refine ⟨1,simplex_rep v31 x ![b-a-c,c,a] ?_ ?_ ?_⟩
    · intro i; fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_three]; linarith
    · intro i; fin_cases i <;> norm_num [v31,Finset.sum_filter,Fin.sum_univ_three,a,b,c] <;> ring_nf <;> rfl
  by_cases hC : a+b ≤ c
  · refine ⟨2,simplex_rep v32 x ![c-a-b,b,a] ?_ ?_ ?_⟩
    · intro i; fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_three]; linarith
    · intro i; fin_cases i <;> norm_num [v32,Finset.sum_filter,Fin.sum_univ_three,a,b,c] <;> ring_nf <;> rfl
  · refine ⟨3,simplex_rep v33 x ![(b+c-a)/2,(a+c-b)/2,(a+b-c)/2] ?_ ?_ ?_⟩
    · intro i; fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_three]; linarith
    · intro i; fin_cases i <;> norm_num [v33,Finset.sum_filter,Fin.sum_univ_three,a,b,c] <;> ring_nf <;> rfl

private theorem covers_two (x : Fin 2 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hs : ∀ s, x s*(∑ i ∈ Finset.univ.erase s, x i) < 1) :
    ∃ c y, (∀ i, 0 ≤ y i) ∧ Represents (two c) x y := by
  by_cases h : ∀ i, x i < 1
  · exact small_two x hx h
  push Not at h
  obtain ⟨s,ha⟩ := h
  have hrep := large_rep s x hx ha (hs s)
  fin_cases s
  · exact ⟨2,hrep⟩
  · exact ⟨3,hrep⟩

/-- The seven charts cover the scalar projection under the strict principal bounds. -/
theorem covers_three (x : Fin 3 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hs : ∀ s, x s*(∑ i ∈ Finset.univ.erase s, x i) < 1) (hS : (∀ i, x i < 1) → ∑ i, x i < 2) :
    ∃ c y, (∀ i, 0 ≤ y i) ∧ Represents (three c) x y := by
  by_cases h : ∀ i, x i < 1
  · exact small_three x hx h (hS h)
  push Not at h
  obtain ⟨s,ha⟩ := h
  have hrep := large_rep s x hx ha (hs s)
  fin_cases s
  · exact ⟨4,hrep⟩
  · exact ⟨5,hrep⟩
  · exact ⟨6,hrep⟩

def firstTwo : Fin 2 ↪ Fin 13 := ⟨![0,1], by decide +kernel⟩
def firstThree : Fin 3 ↪ Fin 13 := ⟨![0,1,2], by decide +kernel⟩

private theorem unitary_stars (U : Unitary4) (axes : Fin n ↪ Fin 13)
    (hp : ∀ i, (axes i).val < 3) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i * ordinaryCost (weight U) (axes i)) < -expectation (weight U) exceptional)
    (s : Fin n) : x s*(∑ i ∈ Finset.univ.erase s, x i) < 1 :=
  sub_pos.mp (PrincipalSectionPositivity.unitary_slack_pos U axes s (Finset.univ.erase s)
    (hp s) (fun i _ => hp i) (Finset.notMem_erase s _) x hx hc)

/-- Two principal coefficients of a strict, genuine unitary budget admit one of four charts. -/
theorem unitary_two (U : Unitary4) (x : Fin 2 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i * ordinaryCost (weight U) (firstTwo i)) < -expectation (weight U) exceptional) :
    ∃ c y, (∀ i, 0 ≤ y i) ∧ Represents (two c) x y :=
  covers_two x hx (unitary_stars U firstTwo (by decide +kernel) x hx hc)

/-- The total of three principal coefficients below one is strictly below two. -/
theorem unitary_three_sum (U : Unitary4) (x : Fin 3 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i * ordinaryCost (weight U) (firstThree i)) < -expectation (weight U) exceptional)
    (hsmall : ∀ i, x i < 1) : ∑ i, x i < 2 := by
  let τ := canonicalObstruction (weight U)
  let m := ordinaryCost (weight U)
  have hm (i : Fin 13) : 0 ≤ m i := ordinaryCost_nonneg U i
  have hcost : x 0*m 0+x 1*m 1+x 2*m 2 < 2*τ := by
    have h : x 0*m 0+x 1*m 1+x 2*m 2 < -expectation (weight U) exceptional := by
      simpa [Fin.sum_univ_three,firstThree,m] using hc
    dsimp only [τ,canonicalObstruction]
    linarith
  have ht : 0 < τ := by
    linarith only [hcost,mul_nonneg (hx 0) (hm 0),mul_nonneg (hx 1) (hm 1),mul_nonneg (hx 2) (hm 2)]
  have hab : τ^2 ≤ m 0*m 1 := unitary_principal_product U 1 2 (by decide) (by decide) (by decide) ht.le
  have hac : τ^2 ≤ m 0*m 2 := unitary_principal_product U 1 3 (by decide) (by decide) (by decide) ht.le
  have hbc : τ^2 ≤ m 1*m 2 := unitary_principal_product U 2 3 (by decide) (by decide) (by decide) ht.le
  have pair {A B : ℝ} (hA : 0 ≤ A) (hp : τ^2 ≤ A*B) : 2*τ ≤ A+B := by
    have hA' : 0 < A := by
      rcases hA.eq_or_lt with hz | h
      · rw [← hz,zero_mul] at hp
        exact False.elim ((not_lt_of_ge hp) (sq_pos_of_pos ht))
      · exact h
    simpa using SpectralOrbit.reserve_principal_pair hA' hp 1
  rw [Fin.sum_univ_three]
  by_contra! hsum
  have h₀ : 0 ≤ x 0+x 1-x 2 := by linarith only [hsum,hsmall 2]
  have h₁ : 0 ≤ x 0+x 2-x 1 := by linarith only [hsum,hsmall 1]
  have h₂ : 0 ≤ x 1+x 2-x 0 := by linarith only [hsum,hsmall 0]
  nlinarith only [hcost,mul_le_mul_of_nonneg_right (pair (hm 0) hab) h₀,
    mul_le_mul_of_nonneg_right (pair (hm 0) hac) h₁,mul_le_mul_of_nonneg_right (pair (hm 1) hbc) h₂,
    mul_le_mul_of_nonneg_left hsum ht.le]

/-- The strict unitary principal budget admits one of seven charts. -/
theorem unitary_three (U : Unitary4) (x : Fin 3 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i * ordinaryCost (weight U) (firstThree i)) < -expectation (weight U) exceptional) :
    ∃ c y, (∀ i, 0 ≤ y i) ∧ Represents (three c) x y :=
  covers_three x hx (unitary_stars U firstThree (by decide +kernel) x hx hc) (unitary_three_sum U x hx hc)

end OMA.MDO4.PrincipalCharts
