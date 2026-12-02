import MDO4.ProjectiveSection

/-! Read chart coefficient signs from the homogeneous numerator at a packed integer point. -/
namespace OMA.MDO4.CompactPrincipalSigns

open ProjectiveSection (Chart Represents homogeneousNumerator homogeneousNumerator_value)
open SectionPolynomial (Term value)
open FiveChamberCertificate (constant sub)

variable {n k : ℕ}

abbrev NonnegativeOn (charts : Fin k → Chart n) (p : List (Term n)) : Prop :=
  ∀ x : Fin n → ℝ, (∃ c y, (∀ i, 0 ≤ y i) ∧ Represents (charts c) x y) → 0 ≤ value x p

abbrev PositiveOn (charts : Fin k → Chart n) (p : List (Term n)) : Prop :=
  ∀ x : Fin n → ℝ, (∃ c y, (∀ i, 0 ≤ y i) ∧ Represents (charts c) x y) → 0 < value x p

/-- Subtracting a positive constant before checking the sign also covers chart boundaries. -/
def check (D width margin : ℕ) (box : Fin n → ℕ) (c : Chart n) (p : List (Term n)) : Bool :=
  p.all (fun t => decide (∑ i, t.powers i ≤ D)) &&
    SectionExpression.checkNonnegativeAt box width (sub (homogeneousNumerator c D p) (constant margin))

theorem bound (D width margin : ℕ) (box : Fin n → ℕ) (c : Chart n) (p : List (Term n))
    (test : check D width margin box c p = true) (x y : Fin n → ℝ)
    (hy : ∀ i, 0 ≤ y i) (h : Represents c x y) : (margin : ℝ) ≤ c.denominator.value y ^ D * value x p := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at test
  have hh := SectionExpression.nonneg_of_checkNonnegativeAt box width _ test.2 y hy
  simpa only [FiveChamberCertificate.sub_value, FiveChamberCertificate.constant_value, Int.cast_natCast,
    homogeneousNumerator_value c x y h D p test.1, sub_nonneg] using hh

theorem nonneg (charts : Fin k → Chart n) (D width : ℕ) (box : Fin n → ℕ) (p : List (Term n))
    (test : ∀ c, check D width 0 box (charts c) p = true) (x : Fin n → ℝ)
    (cover : ∃ c y, (∀ i, 0 ≤ y i) ∧ Represents (charts c) x y) : 0 ≤ value x p := by
  obtain ⟨c,y,hy,h⟩ := cover
  exact (mul_nonneg_iff_of_pos_left (pow_pos h.1 D)).mp (by simpa using bound D width 0 box _ p (test c) x y hy h)

theorem pos (charts : Fin k → Chart n) (D width : ℕ) (box : Fin n → ℕ) (p : List (Term n))
    (test : ∀ c, check D width 1 box (charts c) p = true) (x : Fin n → ℝ)
    (cover : ∃ c y, (∀ i, 0 ≤ y i) ∧ Represents (charts c) x y) : 0 < value x p := by
  obtain ⟨c,y,hy,h⟩ := cover
  apply (mul_pos_iff_of_pos_left (pow_pos h.1 D)).mp
  have hb := bound D width 1 box _ p (test c) x y hy h
  exact lt_of_lt_of_le (by norm_num) hb

end OMA.MDO4.CompactPrincipalSigns
