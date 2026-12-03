import MDO4.UnitIntervalCone
import MDO4.CompactCoefficientExpressions

/-! Interval signs for a conic certificate with an independent strict term. -/
namespace OMA.MDO4.CompactRow4Core

open scoped BigOperators
open SectionPolynomial (Term value)
open SectionExpression (Expr)
open FiveChamberCertificate (constant constant_value sub sub_value)
open FiveChamberCoordinates (power power_value)
open FiveChamberUnitInterval (bounded bounded_value translated translated_value)
open ProjectiveSection (natTable)

variable {s n k : ℕ}

private def product : List (Expr n) → Expr n
  | [] => constant 1
  | h :: t => .mul h (product t)

private theorem product_value {R : Type*} [CommRing R] (e : List (Expr n)) (x : Fin n → R) :
    (product e).value x = (e.map (fun f => f.value x)).prod := by
  induction e with
  | nil => simp [product]
  | cons a e ih => simp [product, Expr.value, ih]

/-- Evaluate a sparse polynomial at a list of arithmetic expressions. -/
def substitute (args : Fin s → Expr n) : List (Term s) → Expr n
  | [] => constant 0
  | t :: l => .add (.mul (constant t.coefficient) (product (List.ofFn fun i => power (args i) (t.powers i))))
      (substitute args l)

theorem substitute_value {R : Type*} [CommRing R] (args : Fin s → Expr n) (q : List (Term s)) (x : Fin n → R) :
    (substitute args q).value x = value (fun i => (args i).value x) q := by
  induction q with
  | nil => simp [substitute, value]
  | cons t l ih =>
    simp only [substitute, Expr.value, constant_value, product_value, List.map_ofFn, Function.comp_apply,
      power_value, List.prod_ofFn, ih, value]

noncomputable def parameter (upper : Bool) (i : Fin s) (x : Fin s → ℝ) : Fin s → ℝ :=
  Function.update x i (if upper then x i-1 else x i/(1-x i))

theorem parameter_nonneg (upper : Bool) (i : Fin s) (x : Fin s → ℝ) (hx : ∀ j, 0 ≤ x j)
    (h : if upper then 1 ≤ x i else x i < 1) (j : Fin s) : 0 ≤ parameter upper i x j := by
  by_cases he : j=i
  · subst j
    cases upper
    · simpa [parameter] using div_nonneg (hx i) (sub_pos.mpr h).le
    · simpa [parameter] using sub_nonneg.mpr h
  · simpa only [parameter, Function.update_of_ne he] using hx j

theorem chart_value (upper : Bool) (i : Fin s) (x : Fin s → ℝ) (hx : ∀ j, 0 ≤ x j)
    (h : if upper then 1 ≤ x i else x i < 1) (p : List (Term s)) :
    ∃ u : ℝ, 0 < u ∧ (UnitIntervalCone.transform upper i p).value (parameter upper i x) = u * value x p := by
  cases upper
  · let z := parameter false i x
    have hp : 0 < 1+z i := add_pos_of_pos_of_nonneg zero_lt_one (parameter_nonneg false i x hx h i)
    have hu := sub_pos.mpr h
    have back : Function.update z i (z i/(1+z i)) = x := by
      ext j
      by_cases hh : j=i
      · subst j
        simp only [z, parameter, Bool.false_eq_true, if_false, Function.update_self]
        field_simp [hu.ne']
        ring
      · simp [z, parameter, Function.update_of_ne hh]
    refine ⟨(1+z i)^(SectionFactorization.exponentBound i p),pow_pos hp _,?_⟩
    simpa only [UnitIntervalCone.transform, Bool.false_eq_true, if_false, back] using bounded_value i p z hp
  · refine ⟨1,zero_lt_one,?_⟩
    simpa only [UnitIntervalCone.transform, if_true, parameter, Expr.value, one_mul] using
      translated_value i (.table p) x

structure Certificate (k : ℕ) where
  scale : ℕ
  radix : ℕ
  weights : List (Fin k × List ℕ)

private def weighted (c : Certificate k) (g : Fin k → Expr s) : List (Fin k × List ℕ) → Expr s
  | [] => constant 0
  | (j,w) :: l => .add (.mul (.table (natTable c.radix w)) (g j)) (weighted c g l)

def residual (c : Certificate k) (q anchor : Expr s) (g : Fin k → Expr s) : Expr s :=
  sub (.mul (constant c.scale) q) (.add (.mul (constant c.scale) anchor) (weighted c g c.weights))

theorem positive (c : Certificate k) (q anchor : Expr s) (g : Fin k → Expr s)
    (hscale : 0 < c.scale) (box : Fin s → ℕ) (width : ℕ)
    (hc : SectionExpression.checkNonnegativeAt box width (residual c q anchor g) = true)
    (z : Fin s → ℝ) (hz : ∀ i, 0 ≤ z i) (ha : 0 < anchor.value z) (hg : ∀ j, 0 ≤ (g j).value z) :
    0 < q.value z := by
  have hW (l : List (Fin k × List ℕ)) : 0 ≤ (weighted c g l).value z := by
    induction l with
    | nil => simp [weighted]
    | cons t l ih =>
      obtain ⟨j,w⟩ := t
      exact add_nonneg (mul_nonneg (SectionPolynomial.value_nonneg z hz _
        (ProjectiveSection.natTable_nonneg c.radix w)) (hg j)) ih
  have hn := SectionExpression.nonneg_of_checkNonnegativeAt box width _ hc z hz
  have hscale' : (0 : ℝ) < c.scale := by exact_mod_cast hscale
  simp only [residual, sub_value, Expr.value, constant_value, Int.cast_natCast] at hn
  exact (mul_pos_iff_of_pos_left hscale').mp (by linarith only [hn,hW c.weights,mul_pos hscale' ha])

end OMA.MDO4.CompactRow4Core
