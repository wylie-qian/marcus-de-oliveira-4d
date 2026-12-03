import MDO4.UnitIntervalCone

/-! Chart sign certificates which compute the coefficient remainder from the retained generators. -/
namespace OMA.MDO4.CompactChartRemainder

open scoped BigOperators
open SectionExpression (Expr checkNonnegativeAt nonneg_of_checkNonnegativeAt)
open SectionPolynomial (Term value)
open FiveChamberCertificate (constant sub sub_value constant_value)
open ProjectiveSection (Chart Represents homogeneousNumerator homogeneousNumerator_value natTable)

theorem left_nonneg {s : ℕ} (d : Fin s → ℕ) (w : ℕ) (p g : Expr s)
    (h : checkNonnegativeAt d w (sub p g) = true) (z : Fin s → ℝ) (hz : ∀ i, 0 ≤ z i)
    (hg : 0 ≤ g.value z) : 0 ≤ p.value z := by
  have hr := nonneg_of_checkNonnegativeAt d w _ h z hz
  rw [sub_value] at hr
  linarith only [hg,hr]

def projectiveResidual {s : ℕ} (D q : ℕ) (c : Chart s) (p : List (Term s)) (g : Expr s) : Expr s :=
  sub (.mul (constant q) (homogeneousNumerator c D p)) g

def projectiveCheck {s : ℕ} (d : Fin s → ℕ) (w D q : ℕ) (c : Chart s)
    (p : List (Term s)) (g : Expr s) : Bool :=
  decide (0 < q) && p.all (fun t => decide (∑ i, t.powers i ≤ D)) &&
    checkNonnegativeAt d w (projectiveResidual D q c p g)

/-- A computed nonnegative remainder proves a sign in the denominator-cleared chart. -/
theorem projective_nonneg {s : ℕ} (d : Fin s → ℕ) (w D q : ℕ) (c : Chart s)
    (p : List (Term s)) (g : Expr s) (h : projectiveCheck d w D q c p g = true)
    (x z : Fin s → ℝ) (hz : ∀ i, 0 ≤ z i) (rep : Represents c x z) (hg : 0 ≤ g.value z) :
    0 ≤ value x p := by
  simp only [projectiveCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have hp := left_nonneg d w (.mul (constant q) (homogeneousNumerator c D p)) g h.2 z hz hg
  simp only [Expr.value, constant_value, Int.cast_natCast,
    homogeneousNumerator_value c x z rep D p h.1.2] at hp
  have hq : (0 : ℝ) < q := by exact_mod_cast h.1.1
  exact (mul_nonneg_iff_of_pos_left (pow_pos rep.1 D)).mp ((mul_nonneg_iff_of_pos_left hq).mp hp)

structure UnitCertificate (s k : ℕ) where
  box : Fin s → ℕ
  width : ℕ
  scale : ℕ
  weights : Fin k → List ℕ

private def sum {s : ℕ} : List (Expr s) → Expr s
  | [] => constant 0
  | a::l => .add a (sum l)

private theorem sum_nonneg {s : ℕ} (l : List (Expr s)) (z : Fin s → ℝ)
    (h : ∀ t ∈ l, 0 ≤ t.value z) : 0 ≤ (sum l).value z := by
  induction l with
  | nil => simp [sum]
  | cons a l ih => exact add_nonneg (h a List.mem_cons_self) (ih fun t ht => h t (List.mem_cons_of_mem _ ht))

private def weighted {s k : ℕ} (radix : ℕ) (high : Bool) (i : Fin s)
    (g : Fin k → List (Term s)) (c : UnitCertificate s k) : Expr s :=
  sum (List.ofFn fun j => .mul (.table (natTable radix (c.weights j))) (UnitIntervalCone.transform high i (g j)))

def unitResidual {s k : ℕ} (radix : ℕ) (high : Bool) (i : Fin s) (g : Fin k → List (Term s))
    (p : List (Term s)) (c : UnitCertificate s k) : Expr s :=
  sub (.mul (constant c.scale) (UnitIntervalCone.transform high i p)) (weighted radix high i g c)

def unitCheck {s k : ℕ} (radix : ℕ) (high : Bool) (i : Fin s) (g : Fin k → List (Term s))
    (p : List (Term s)) (c : UnitCertificate s k) : Bool :=
  decide (0 < c.scale) && checkNonnegativeAt c.box c.width (unitResidual radix high i g p c)

/-- The two signs of the unit-coordinate chart can use the same computed remainder rule. -/
theorem unit_nonneg {s k : ℕ} (radix : ℕ) (i : Fin s) (g : Fin k → List (Term s))
    (p : List (Term s)) (c : Bool → UnitCertificate s k) (h : ∀ high, unitCheck radix high i g p (c high) = true)
    (x : Fin s → ℝ) (hx : ∀ j, 0 ≤ x j) (hg : ∀ j, 0 ≤ value x (g j)) : 0 ≤ value x p := by
  obtain ⟨high,z,hz,hval⟩ := UnitIntervalCone.cover i x hx
  have he := h high
  simp only [unitCheck, Bool.and_eq_true, decide_eq_true_eq] at he
  have hw : 0 ≤ (weighted radix high i g (c high)).value z := by
    apply sum_nonneg
    intro t ht
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ht
    exact mul_nonneg (SectionPolynomial.value_nonneg z hz _ (ProjectiveSection.natTable_nonneg _ _))
      ((hval (g j)).mpr (hg j))
  have hp := left_nonneg _ _ (.mul (constant (c high).scale) (UnitIntervalCone.transform high i p))
    (weighted radix high i g (c high)) he.2 z hz hw
  simp only [Expr.value, constant_value, Int.cast_natCast] at hp
  have hs : (0:ℝ) < (c high).scale := by exact_mod_cast he.1
  exact (hval p).mp ((mul_nonneg_iff_of_pos_left hs).mp hp)

end OMA.MDO4.CompactChartRemainder
