import MDO4.SixRow96ChartsData
import MDO4.LaurentFastValue

/-! Checked coefficient lower bounds in the rational charts for section 96. -/
namespace OMA.MDO4.SixRow96Packed

open scoped BigOperators Matrix
open SectionExpression (Expr)
open SectionPolynomial (Term value)
open LaurentSection (Chart Represents scalarProduct)
open SixRow96ChartsData (numerator denominator box bits)
open SixRow96Radial (terms wTable weighted)

private def basis (j i : Fin 12) : ℕ := if i = j then 1 else 0
private abbrev numIndex : Fin 6 → Fin 12 := Fin.castAdd 6
private abbrev denIndex : Fin 6 → Fin 12 := Fin.natAdd 6

def chart (c : Fin 5) : Chart 6 6 12 where
  factor := Fin.append (m := 6) (n := 6) (fun i => Expr.table (numerator c i)) (fun i => Expr.table (denominator c i))
  numerator i := basis (numIndex i)
  denominator i := basis (denIndex i)

def degrees : Fin 6 → ℕ := ![3,3,3,2,2,2]

def clearing : Fin 12 → ℕ := Fin.append (m := 6) (n := 6) (fun _ => 0) degrees

def cacheCaps : Fin 12 → ℕ := Fin.append degrees degrees

def lower (k : Fin 5) : List (Term 6) := ⟨-1,![0,0,1,0,0,0]⟩ :: wTable k

private theorem lower_value (k : Fin 5) (x : Fin 6 → ℝ) : value x (lower k) = value x (wTable k)-x 2 := by
  simp [lower,value,Fin.prod_univ_six,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four]
  ring

private theorem basis_value (c : Fin 5) (z : Fin 6 → ℝ) (j : Fin 12) :
    scalarProduct (chart c) z (basis j) = ((chart c).factor j).value z := by
  rw [scalarProduct,Finset.prod_eq_single j]
  · simp [basis]
  · intro i _ hi
    simp [basis,hi]
  · simp

/-- The chart is represented when the six denominator-cleared coordinate identities hold. -/
theorem represents_of_tables (c : Fin 5) (x z : Fin 6 → ℝ)
    (h : ∀ i, 0 < value z (denominator c i) ∧ x i*value z (denominator c i) = value z (numerator c i)) :
    Represents (chart c) x z := by
  constructor
  · intro i
    change 0 < scalarProduct (chart c) z (basis (denIndex i))
    rw [basis_value]
    simpa only [chart,Fin.append_right,Expr.value] using (h i).1
  · intro i
    change _ * scalarProduct (chart c) z (basis (denIndex i)) = scalarProduct (chart c) z (basis (numIndex i))
    rw [basis_value,basis_value]
    simpa only [chart,Fin.append_right,Fin.append_left,Expr.value] using (h i).2

private theorem clearing_pos (c : Fin 5) (x z : Fin 6 → ℝ) (h : Represents (chart c) x z) :
    0 < scalarProduct (chart c) z clearing := by
  rw [scalarProduct,Fin.prod_univ_add (a := 6) (b := 6)]
  simp only [clearing, Fin.append_left, Fin.append_right, pow_zero, Finset.prod_const_one, one_mul]
  apply Finset.prod_pos
  intro i _
  have hp := h.positive i
  change 0 < scalarProduct (chart c) z (basis (denIndex i)) at hp
  rw [basis_value] at hp
  exact pow_pos hp _

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem degree_source : ∀ t ∈ terms, ∀ i, t.powers i ≤ degrees i := by decide +kernel

private theorem degree_lower (k : Fin 5) {t : Term 6} (ht : t ∈ lower k) : ∀ i, t.powers i ≤ degrees i := by
  rcases List.mem_cons.mp ht with rfl | hm
  · intro i
    fin_cases i <;> decide
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
    exact degree_source u hu

private theorem bounds (c : Fin 5) (t : Term 6) (h : ∀ i, t.powers i ≤ degrees i) :
    LaurentSection.termBound (chart c) clearing t := by
  intro j
  change (∑ i, basis (denIndex i) j*t.powers i) ≤ clearing j + ∑ i, basis (numIndex i) j*t.powers i
  refine Fin.addCases (m := 6) (n := 6) ?_ ?_ j
  · intro k
    have hNe (i : Fin 6) : numIndex k ≠ denIndex i := by
      intro he
      have hh := congrArg Fin.val he
      simp only [Fin.val_castAdd,Fin.val_natAdd] at hh
      omega
    simp only [basis,hNe,if_false,zero_mul,Finset.sum_const_zero,Nat.zero_le]
  · intro k
    have he : (∑ i : Fin 6, basis (denIndex i) (denIndex k)*t.powers i) = t.powers k := by
      rw [Finset.sum_eq_single k]
      · simp [basis]
      · intro i _ hi
        have hn : denIndex k ≠ denIndex i := fun hh => hi ((Fin.natAdd_injective 6 6 hh).symm)
        simp only [basis,hn,if_false,zero_mul]
      · simp
    rw [he]
    rw [show clearing (denIndex k) = degrees k from Fin.append_right _ _ _]
    exact (h k).trans (Nat.le_add_right _ _)

def expression (c k : Fin 5) : Expr 6 := LaurentSection.cleared (chart c) clearing (lower k)

def fast (c k : Fin 5) (x : Fin 6 → ℤ) : ℤ :=
  LaurentFastValue.evaluateWithCaps (chart c) clearing (lower k) cacheCaps x

theorem fast_eq (c k : Fin 5) (x : Fin 6 → ℤ) : fast c k x = (expression c k).value x :=
  LaurentFastValue.evaluateWithCaps_eq _ _ _ _ _

def check (c k : Fin 5) : Bool :=
  SectionExpression.checkNonnegativeAtWith (box c) (bits c) (expression c k) (fast c k)

/-- A nonnegative cleared numerator gives the uniform lower bound in ordinary coordinates. -/
theorem lower_bound_of_sign (c k : Fin 5) (x z : Fin 6 → ℝ)
    (hn : 0 ≤ (expression c k).value z) (h : Represents (chart c) x z) : x 2 ≤ value x (wTable k) := by
  rw [expression,LaurentSection.cleared_value _ _ _ x z h (fun t ht => bounds c t (degree_lower k ht))] at hn
  have hp := (mul_nonneg_iff_of_pos_left (clearing_pos c x z h)).mp hn
  rw [lower_value] at hp
  exact sub_nonneg.mp hp

theorem lower_bound (c k : Fin 5) (hCheck : check c k = true) (x z : Fin 6 → ℝ)
    (hz : ∀ i, 0 ≤ z i) (h : Represents (chart c) x z) : x 2 ≤ value x (wTable k) :=
  lower_bound_of_sign c k x z (SectionExpression.nonneg_of_checkNonnegativeAtWith _ _ _ _ (fast_eq c k) hCheck z hz) h

end OMA.MDO4.SixRow96Packed
