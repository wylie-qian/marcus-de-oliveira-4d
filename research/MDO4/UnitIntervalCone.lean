import MDO4.FiveChamberUnitInterval
import MDO4.ProjectiveSection

/-! Nonnegative monomial combinations of signed generators on either side of a unit threshold. -/
namespace OMA.MDO4.UnitIntervalCone

open SectionExpression (Expr)
open SectionPolynomial (Term value)
open FiveChamberCertificate (constant)
open FiveChamberUnitInterval (translated bounded translated_value bounded_value)
open ProjectiveSection (natTable)
variable {s k : ℕ}

def transform (high : Bool) (i : Fin s) (l : List (Term s)) : Expr s :=
  if high then translated i (.table l) else bounded i l

theorem cover (i : Fin s) (x : Fin s → ℝ) (hx : ∀ j, 0 ≤ x j) :
    ∃ (high : Bool) (y : Fin s → ℝ), (∀ j, 0 ≤ y j) ∧
      ∀ p : List (Term s), (0 ≤ (transform high i p).value y ↔ 0 ≤ value x p) := by
  by_cases h : 1 ≤ x i
  · let y := Function.update x i (x i-1)
    refine ⟨true,y,?_,?_⟩
    · intro j
      by_cases hj : j = i
      · subst j; simpa only [y,Function.update_self] using sub_nonneg.mpr h
      · simpa only [y,Function.update_of_ne hj] using hx j
    · intro p
      simp only [transform,if_true,y,translated_value,Expr.value]
  · have hd : 0 < 1-x i := sub_pos.mpr (lt_of_not_ge h)
    let y := Function.update x i (x i/(1-x i))
    have hy (j : Fin s) : 0 ≤ y j := by
      by_cases hj : j = i
      · subst j; simpa only [y,Function.update_self] using div_nonneg (hx i) hd.le
      · simpa only [y,Function.update_of_ne hj] using hx j
    have hp : 0 < 1+y i := by linarith only [hy i]
    have back : Function.update y i (y i/(1+y i)) = x := by
      funext j
      by_cases hj : j = i
      · subst j
        simp only [y,Function.update_self]
        field_simp [hd.ne']
        ring
      · simp [y,Function.update_of_ne hj]
    refine ⟨false,y,hy,?_⟩
    intro p
    simp only [transform,Bool.false_eq_true,if_false,bounded_value i p y hp,back]
    exact mul_nonneg_iff_of_pos_left (pow_pos hp _)

structure Certificate (k : ℕ) where
  scale : ℕ
  remainder : List ℕ
  weights : Fin k → List ℕ

private def sum (f : Fin k → Expr s) : List (Fin k) → Expr s
  | [] => constant 0
  | j :: js => .add (f j) (sum f js)

private theorem sum_nonneg (f : Fin k → Expr s) (x : Fin s → ℝ) (hs : ∀ j, 0 ≤ (f j).value x)
    (js : List (Fin k)) : 0 ≤ (sum f js).value x := by
  induction js with
  | nil => simp [sum]
  | cons j js ih => exact add_nonneg (hs j) ih

private def combination (radix : ℕ) (g : Fin k → Expr s) (c : Certificate k) : Expr s :=
  .add (.table (natTable radix c.remainder))
    (sum (fun j => .mul (.table (natTable radix (c.weights j))) (g j)) (List.ofFn id))

def check (d radix : ℕ) (high : Bool) (i : Fin (s+1)) (g : Fin k → List (Term (s+1)))
    (p : List (Term (s+1))) (c : Certificate k) : Bool :=
  decide (0 < c.scale) && SectionExpression.checkSlices d (.mul (constant (c.scale : ℤ)) (transform high i p))
    (combination radix (fun j => transform high i (g j)) c)

theorem nonneg (d radix : ℕ) (i : Fin (s+1)) (g : Fin k → List (Term (s+1)))
    (p : List (Term (s+1))) (c : Bool → Certificate k) (h : ∀ high, check d radix high i g p (c high) = true)
    (x : Fin (s+1) → ℝ) (hx : ∀ j, 0 ≤ x j) (hg : ∀ j, 0 ≤ value x (g j)) : 0 ≤ value x p := by
  obtain ⟨high,y,hy,hval⟩ := cover i x hx
  have hc := h high
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
  have positive : (0 : ℝ) < (c high).scale := by exact_mod_cast hc.1
  have he := SectionExpression.value_eq_of_checkSlices d _ _ hc.2 y
  have tableNonneg (l : List ℕ) := SectionPolynomial.value_nonneg y hy _ (ProjectiveSection.natTable_nonneg radix l)
  have H : 0 ≤ (combination radix (fun j => transform high i (g j)) (c high)).value y := by
    apply add_nonneg (tableNonneg _)
    apply sum_nonneg
    exact fun j => mul_nonneg (tableNonneg _) ((hval _).2 (hg j))
  simp only [Expr.value,FiveChamberCertificate.constant_value,Int.cast_natCast] at he
  exact (hval p).mp ((mul_nonneg_iff_of_pos_left positive).mp (he ▸ H))

end OMA.MDO4.UnitIntervalCone
