import MDO4.CompactChamberTable
import MDO4.FiveChamberUnitInterval

/-! Check section remainders on both sides of a unit threshold. -/

namespace OMA.MDO4.CompactFiveThreshold

open SectionExpression (Expr)
open SectionPolynomial (Term value)
open SectionFactorization (exponentBound)
open CompactChamberTable (Certificate checkExpression expression_pos)
open FiveChamberUnitInterval (bounded bounded_value translated translated_value)

variable {s n : ℕ}

def checkBounded (i : Fin s) (g : Fin n → List (Term s)) (strict : Fin n → Bool) (c : Certificate s n) : Bool :=
  checkExpression (bounded i c.sectionTable) (fun j => bounded i (g j)) strict c

def checkTranslated (i : Fin s) (g : Fin n → List (Term s)) (strict : Fin n → Bool) (c : Certificate s n) : Bool :=
  checkExpression (translated i (.table c.sectionTable)) (fun j => translated i (.table (g j))) strict c

/-- A checked logistic numerator supplies strict positivity with the tested coefficient below one. -/
theorem bounded_pos (i : Fin s) (g : Fin n → List (Term s)) (strict : Fin n → Bool) (c : Certificate s n)
    (h : checkBounded i g strict c = true) (x : Fin s → ℝ) (hx : ∀ j, 0 ≤ x j) (hi : x i < 1)
    (hg : ∀ j, 0 ≤ value x (g j)) (hs : ∀ j, strict j = true → 0 < value x (g j)) :
    0 < value x c.sectionTable := by
  have hden : 0 < 1-x i := sub_pos.mpr hi
  let y := Function.update x i (x i/(1-x i))
  have hy (j : Fin s) : 0 ≤ y j := by
    by_cases hji : j = i
    · subst j
      simpa only [y, Function.update_self] using div_nonneg (hx i) hden.le
    · simpa only [y, Function.update_of_ne hji] using hx j
  have hv : 0 < 1+y i := add_pos_of_pos_of_nonneg zero_lt_one (hy i)
  have hback : Function.update y i (y i/(1+y i)) = x := by
    funext j
    by_cases hji : j = i
    · subst j
      simp only [y, Function.update_self]
      have hsum : 1+x i/(1-x i) = 1/(1-x i) := by
        field_simp [hden.ne']
        ring
      rw [hsum]
      field_simp [hden.ne']
    · simp [y, Function.update_of_ne hji]
  have hval (l : List (Term s)) : (bounded i l).value y =
      (1+y i)^(exponentBound i l) * value x l := by
    rw [bounded_value i l y hv, hback]
  have hp := expression_pos (bounded i c.sectionTable) (fun j => bounded i (g j)) strict c h y hy
    (fun j => by rw [hval]; exact mul_nonneg (pow_pos hv _).le (hg j))
    (fun j hj => by rw [hval]; exact mul_pos (pow_pos hv _) (hs j hj))
  rw [hval] at hp
  exact (mul_pos_iff_of_pos_left (pow_pos hv _)).mp hp

/-- Translating by one supplies strict positivity on the closed upper side of the threshold. -/
theorem translated_pos (i : Fin s) (g : Fin n → List (Term s)) (strict : Fin n → Bool) (c : Certificate s n)
    (h : checkTranslated i g strict c = true) (x : Fin s → ℝ) (hx : ∀ j, 0 ≤ x j) (hi : 1 ≤ x i)
    (hg : ∀ j, 0 ≤ value x (g j)) (hs : ∀ j, strict j = true → 0 < value x (g j)) :
    0 < value x c.sectionTable := by
  let y := Function.update x i (x i-1)
  have hy (j : Fin s) : 0 ≤ y j := by
    by_cases hji : j = i
    · subst j
      simpa only [y, Function.update_self] using sub_nonneg.mpr hi
    · simpa only [y, Function.update_of_ne hji] using hx j
  have hp := expression_pos (translated i (.table c.sectionTable)) (fun j => translated i (.table (g j)))
    strict c h y hy (fun j => (translated_value i (.table (g j)) x).symm ▸ hg j)
    (fun j hj => (translated_value i (.table (g j)) x).symm ▸ hs j hj)
  simpa only [y, translated_value, Expr.value] using hp

end OMA.MDO4.CompactFiveThreshold
