import MDO4.FiveChamberCoordinates

/-! The two polynomial charts at the unit threshold for one ordinary coefficient. -/

namespace OMA.MDO4.FiveChamberUnitInterval

open scoped BigOperators
open SectionExpression (Expr)
open SectionPolynomial (Term value)
open FiveChamberCertificate (Certificate coordinate constant checkExpression)
open FiveChamberCoordinates (replace replace_value power)
open SectionFactorization (exponentBound)

variable {s n : ℕ}

def translated (i : Fin s) (p : Expr s) : Expr s :=
  replace i (.add (constant 1) (coordinate i)) p

private theorem translated_value (i : Fin s) (p : Expr s) (x : Fin s → ℝ) :
    (translated i p).value (Function.update x i (x i-1)) = p.value x := by
  rw [translated, replace_value]
  simp only [Expr.value, FiveChamberCertificate.constant_value,
    FiveChamberCertificate.coordinate_value, Int.cast_one, Function.update_self]
  have h : 1+(x i-1) = x i := by ring
  rw [h]
  congr
  funext j
  by_cases hj : j = i
  · subst j
    simp
  · simp [Function.update_of_ne hj]

private theorem product_pos (d : ℕ) (g : Fin n → Expr s) (strict : Fin n → Bool)
    (transform : List (Term s) → Expr s) (q : List (Term s)) (rows : List (Certificate s n))
    (hprod : SectionFactorization.check 3 q (rows.map Certificate.factor) = true)
    (hrows : rows.all (fun c => checkExpression d g strict c (transform c.factor)) = true)
    (x y : Fin s → ℝ) (hy : ∀ i, 0 ≤ y i)
    (hrec : ∀ l, 0 < (transform l).value y → 0 < value x l)
    (hg : ∀ i, 0 ≤ (g i).value y) (hs : ∀ i, strict i = true → 0 < (g i).value y) :
    0 < value x q := by
  rw [SectionFactorization.value_product_of_check 3 _ _ hprod]
  apply List.prod_pos
  intro v hv
  rw [List.map_map] at hv
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hv
  exact hrec c.factor (FiveChamberCertificate.expression_pos d g strict c _
    (List.all_eq_true.mp hrows c hc) y hy hg hs)

/-- Translate the distinguished coefficient by one on its closed upper range. -/
theorem translated_product_pos (i : Fin s) (d : ℕ) (g : Fin n → Expr s) (strict : Fin n → Bool)
    (q : List (Term s)) (rows : List (Certificate s n))
    (hprod : SectionFactorization.check 3 q (rows.map Certificate.factor) = true)
    (hrows : rows.all (fun c => checkExpression d (fun j => translated i (g j)) strict c
      (translated i (.table c.factor))) = true)
    (x : Fin s → ℝ) (hx : ∀ j, 0 ≤ x j) (hi : 1 ≤ x i)
    (hg : ∀ j, 0 ≤ (g j).value x) (hs : ∀ j, strict j = true → 0 < (g j).value x) :
    0 < value x q := by
  let y := Function.update x i (x i-1)
  have hy (j : Fin s) : 0 ≤ y j := by
    by_cases h : j = i
    · subst j
      simpa only [y, Function.update_self] using sub_nonneg.mpr hi
    · simpa only [y, Function.update_of_ne h] using hx j
  refine product_pos d (fun j => translated i (g j)) strict (fun l => translated i (.table l))
    q rows hprod hrows x y hy (fun l h => ?_) ?_ ?_
  · simpa only [y, translated_value, Expr.value] using h
  · exact fun j => (translated_value i (g j) x).symm ▸ hg j
  · exact fun j h => (translated_value i (g j) x).symm ▸ hs j h

private def boundedAt (i : Fin s) (D : ℕ) : List (Term s) → Expr s
  | [] => constant 0
  | t :: l =>
    .add (.mul (.table [t]) (power (.add (constant 1) (coordinate i)) (D-t.powers i)))
      (boundedAt i D l)

/-- Substitute the logistic coordinate and clear the smallest tabulated power
of its positive denominator. -/
def bounded (i : Fin s) (l : List (Term s)) : Expr s :=
  boundedAt i (exponentBound i l) l

private theorem term_logistic (i : Fin s) (D : ℕ) (t : Term s) (hdeg : t.powers i ≤ D)
    (z : Fin s → ℝ) (hz : 0 < 1+z i) :
    value z [t] * (1+z i)^(D-t.powers i) =
      (1+z i)^D * value (Function.update z i (z i/(1+z i))) [t] := by
  let J := (Finset.univ : Finset (Fin s)).erase i
  let F := (t.coefficient : ℝ)*(∏ j ∈ J, z j^t.powers j)
  have hleft : value z [t] = F*z i^t.powers i := by
    simp only [value, add_zero,F,J]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    ring
  have hright : value (Function.update z i (z i/(1+z i))) [t] = F*(z i/(1+z i))^t.powers i := by
    simp only [value,add_zero,F]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    have he : (∏ j ∈ J, Function.update z i (z i/(1+z i)) j^t.powers j) =
        ∏ j ∈ J, z j^t.powers j := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [he]
    ring
  have hpow : (1+z i)^D = (1+z i)^t.powers i*(1+z i)^(D-t.powers i) := by
    rw [← pow_add, Nat.add_sub_of_le hdeg]
  rw [hleft, hright, div_pow, hpow]
  field_simp [hz.ne']

private theorem boundedAt_value (i : Fin s) (D : ℕ) (l : List (Term s))
    (hdeg : ∀ t ∈ l, t.powers i ≤ D) (z : Fin s → ℝ) (hz : 0 < 1+z i) :
    (boundedAt i D l).value z =
      (1+z i)^D * value (Function.update z i (z i/(1+z i))) l := by
  induction l with
  | nil => simp [boundedAt, value]
  | cons t l ih =>
    have hu := term_logistic i D t (hdeg t List.mem_cons_self) z hz
    have hL := ih (fun a ha => hdeg a (List.mem_cons_of_mem _ ha))
    simp only [boundedAt, Expr.value, FiveChamberCoordinates.power_value,
      FiveChamberCertificate.constant_value, FiveChamberCertificate.coordinate_value, Int.cast_one]
    rw [hu,hL]
    simp only [value]
    ring

private theorem exponents_le (i : Fin s) (l : List (Term s)) (t : Term s) (ht : t ∈ l) :
    t.powers i ≤ exponentBound i l := by
  induction l with
  | nil => simp at ht
  | cons a l ih =>
    rcases List.mem_cons.mp ht with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

private theorem bounded_value (i : Fin s) (l : List (Term s)) (z : Fin s → ℝ) (hz : 0 < 1+z i) :
    (bounded i l).value z =
      (1+z i)^(exponentBound i l) * value (Function.update z i (z i/(1+z i))) l :=
  boundedAt_value i _ l (exponents_le i l) z hz

/-- The bounded nonnegative range admits polynomial certificates with a
positive cleared denominator. -/
theorem bounded_product_pos (i : Fin s) (d : ℕ) (g : Fin n → List (Term s)) (strict : Fin n → Bool)
    (q : List (Term s)) (rows : List (Certificate s n))
    (hprod : SectionFactorization.check 3 q (rows.map Certificate.factor) = true)
    (hrows : rows.all (fun c => checkExpression d (fun j => bounded i (g j)) strict c
      (bounded i c.factor)) = true)
    (x : Fin s → ℝ) (hx : ∀ j, 0 ≤ x j) (hi : x i < 1)
    (hg : ∀ j, 0 ≤ value x (g j)) (hs : ∀ j, strict j = true → 0 < value x (g j)) :
    0 < value x q := by
  have hden : 0 < 1-x i := sub_pos.mpr hi
  let y := Function.update x i (x i/(1-x i))
  have hy (j : Fin s) : 0 ≤ y j := by
    by_cases h : j = i
    · subst j
      simpa only [y, Function.update_self] using div_nonneg (hx i) hden.le
    · simpa only [y, Function.update_of_ne h] using hx j
  have hv : 0 < 1+y i := by have h := hy i; positivity
  have hback : Function.update y i (y i/(1+y i)) = x := by
    funext j
    by_cases h : j = i
    · subst j
      simp only [y, Function.update_self]
      have hsum : 1+x i/(1-x i) = 1/(1-x i) := by
        field_simp [hden.ne']
        ring
      rw [hsum]
      field_simp [hden.ne']
    · simp [y, Function.update_of_ne h]
  have hval (l : List (Term s)) : (bounded i l).value y =
      (1+y i)^(exponentBound i l) * value x l := by
    rw [bounded_value i l y hv,hback]
  refine product_pos d _ strict _ q rows hprod hrows x y hy ?_ ?_ ?_
  · intro l hl
    rw [hval] at hl
    exact (mul_pos_iff_of_pos_left (pow_pos hv _)).1 hl
  · intro j
    rw [hval]
    exact mul_nonneg (pow_pos hv _).le (hg j)
  · intro j hj
    rw [hval]
    exact mul_pos (pow_pos hv _) (hs j hj)

end OMA.MDO4.FiveChamberUnitInterval
