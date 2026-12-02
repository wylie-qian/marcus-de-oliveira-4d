import MDO4.SectionFactorization
import MDO4.KroneckerSlices
import MDO4.PackedSignCertificate
import MDO4.PackedSignSlicing
import MDO4.KroneckerMixed

/-! Exact equalities between arithmetic expressions in signed matching factors. -/
namespace OMA.MDO4.SectionExpression

open MvPolynomial PolynomialBounds SectionPolynomial
variable {s : ℕ}

/-- Arithmetic operations needed in the finite positivity certificates. -/
inductive Expr (s : ℕ)
  | table (l : List (Term s))
  | add (a b : Expr s)
  | mul (a b : Expr s)
  | neg (a : Expr s)

namespace Expr

def value {R : Type*} [CommRing R] : Expr s → (Fin s → R) → R
  | .table l, x => SectionPolynomial.value x l
  | .add a b, x => a.value x + b.value x
  | .mul a b, x => a.value x * b.value x
  | .neg a, x => -a.value x

private noncomputable def poly : Expr s → MvPolynomial (Fin s) ℤ
  | .table l => polynomial l
  | .add a b => a.poly + b.poly
  | .mul a b => a.poly * b.poly
  | .neg a => -a.poly

private def bound : Expr s → ℕ
  | .table l => mass l
  | .add a b => a.bound + b.bound
  | .mul a b => a.bound * b.bound
  | .neg a => a.bound

private def deg (i : Fin s) : Expr s → ℕ
  | .table l => SectionFactorization.exponentBound i l
  | .add a b => max (a.deg i) (b.deg i)
  | .mul a b => a.deg i + b.deg i
  | .neg a => a.deg i

private theorem size (a : Expr s) : Majorized a.poly a.bound := by
  induction a with
  | table l => exact majorized_polynomial l
  | add a b ha hb => exact PolynomialBounds.add ha hb
  | mul a b ha hb => exact PolynomialBounds.mul ha hb
  | neg a ha => exact PolynomialBounds.neg ha

private theorem degree (i : Fin s) (a : Expr s) : a.poly.degreeOf i ≤ a.deg i := by
  induction a with
  | table l => exact SectionFactorization.degree_le_exponentBound i l
  | add a b ha hb => exact (degreeOf_add_le i _ _).trans (max_le_max ha hb)
  | mul a b ha hb => exact (degreeOf_mul_le i _ _).trans (Nat.add_le_add ha hb)
  | neg a ha => simpa only [poly, deg, degreeOf_neg] using ha

private theorem eval₂_poly {R : Type*} [CommRing R] (x : Fin s → R) (a : Expr s) :
    MvPolynomial.eval₂Hom (Int.castRingHom R) x a.poly = a.value x := by
  induction a with
  | table l => exact eval₂_polynomial x l
  | add a b ha hb => simp only [poly, value, map_add, ha, hb]
  | mul a b ha hb => simp only [poly, value, map_mul, ha, hb]
  | neg a ha => simp only [poly, value, map_neg, ha]

private theorem eval_poly (x : Fin s → ℤ) (a : Expr s) :
    MvPolynomial.eval x a.poly = a.value x := by
  induction a with
  | table l => exact eval_polynomial x l
  | add a b ha hb => simp only [poly, value, map_add, ha, hb]
  | mul a b ha hb => simp only [poly, value, map_mul, ha, hb]
  | neg a ha => simp only [poly, value, map_neg, ha]

end Expr

private def base (a b : Expr s) : ℤ := ((a.bound + b.bound + 1 : ℕ) : ℤ)

/-- A degree bound and one integer equality suffice for equality of the complete expressions. -/
def check (d : ℕ) (a b : Expr s) : Bool :=
  let x := fun i : Fin s => (base a b)^((d+1)^i.val)
  decide (∀ i, a.deg i ≤ d ∧ b.deg i ≤ d) && decide (a.value x = b.value x)

/-- The checked expressions agree everywhere over any commutative ring. -/
theorem value_eq_of_check {R : Type*} [CommRing R] (d : ℕ) (a b : Expr s)
    (h : check d a b = true) (x : Fin s → R) : a.value x = b.value x := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hd, hv⟩ := h
  have he : a.poly = b.poly := by
    apply KroneckerCertificate.eq_of_kronecker_eval_eq d _ _ (b := base a b)
    · dsimp only [base]
      positivity
    · exact fun i => (a.degree i).trans (hd i).1
    · exact fun i => (b.degree i).trans (hd i).2
    · intro m
      have hm := (abs_sub _ _).trans (add_le_add (abs_coeff_le a.size m) (abs_coeff_le b.size m))
      exact hm.trans_lt (by simp [base])
    · simpa only [Expr.eval_poly] using hv
  rw [← Expr.eval₂_poly, ← Expr.eval₂_poly, he]

/-- Interpolate the first coordinate and use a shorter Kronecker integer for the others. -/
def checkSlices (d : ℕ) (a b : Expr (s+1)) : Bool :=
  let tail := fun i : Fin s => (base a b)^((d+1)^i.val)
  decide (∀ i, a.deg i ≤ d ∧ b.deg i ≤ d) &&
    decide (∀ k : Fin (d+1), a.value (Fin.cons (k.val : ℤ) tail) = b.value (Fin.cons (k.val : ℤ) tail))

theorem value_eq_of_checkSlices {R : Type*} [CommRing R] (d : ℕ) (a b : Expr (s+1))
    (h : checkSlices d a b = true) (x : Fin (s+1) → R) : a.value x = b.value x := by
  simp only [checkSlices,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hd,hv⟩ := h
  have he : a.poly = b.poly := by
    apply KroneckerSlices.eq_of_slices a.poly b.poly (d := d) (b := base a b) (f := fun k => (k.val : ℤ))
    · dsimp only [base]
      positivity
    · exact fun i => (a.degree i).trans (hd i).1
    · exact fun i => (b.degree i).trans (hd i).2
    · intro m
      exact ((abs_sub _ _).trans (add_le_add (abs_coeff_le a.size m) (abs_coeff_le b.size m))).trans_lt
        (by simp [base])
    · exact fun _ _ h => Fin.ext (Int.ofNat_inj.mp h)
    · simpa only [Expr.eval_poly] using hv
  rw [← Expr.eval₂_poly, ← Expr.eval₂_poly, he]

/-- Check an exact identity with a separate degree bound for each coordinate. -/
def checkMixedSlices (d : Fin (s+1) → ℕ) (w : ℕ) (a b : Expr (s+1)) : Bool :=
  let tail := fun i : Fin s => (((1 : ℕ) <<< (w*PackedSignCertificate.place (d ∘ Fin.succ) i)) : ℤ)
  decide (a.bound+b.bound < 2^w) &&
  (decide (∀ i, a.deg i ≤ d i ∧ b.deg i ≤ d i) &&
    decide (∀ k : Fin (d 0+1), a.value (Fin.cons (k.val : ℤ) tail) = b.value (Fin.cons (k.val : ℤ) tail)))

/-- The mixed-radix check certifies equality over every commutative ring. -/
theorem value_eq_of_checkMixedSlices {R : Type*} [CommRing R] (d : Fin (s+1) → ℕ) (w : ℕ)
    (a b : Expr (s+1)) (h : checkMixedSlices d w a b = true) (x : Fin (s+1) → R) :
    a.value x = b.value x := by
  simp only [checkMixedSlices,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hb,hd,hv⟩ := h
  have he : a.poly = b.poly := by
    apply KroneckerMixed.eq_of_slices d a.poly b.poly (b := (2:ℤ)^w) (f := fun k => (k.val : ℤ))
    · positivity
    · exact fun i => (a.degree i).trans (hd i).1
    · exact fun i => (b.degree i).trans (hd i).2
    · intro m
      have ht := (abs_sub _ _).trans (add_le_add (abs_coeff_le a.size m) (abs_coeff_le b.size m))
      exact ht.trans_lt (by exact_mod_cast hb)
    · exact fun _ _ h => Fin.ext (Int.ofNat_inj.mp h)
    · simpa only [Expr.eval_poly,Nat.shiftLeft_eq,one_mul,Nat.cast_pow,Nat.cast_ofNat,pow_mul] using hv
  rw [← Expr.eval₂_poly, ← Expr.eval₂_poly, he]

/-- A bounded integer mask checks that an expression has nonnegative coefficients. -/
def checkNonnegative (w : ℕ) (e : Expr s) : Bool :=
  decide (e.bound < 2^w) && PackedSignCertificate.checkBox (fun i => e.deg i) w e.value

/-- An explicit box avoids recomputing syntax degrees at every integer coordinate. -/
def checkNonnegativeAt (d : Fin s → ℕ) (w : ℕ) (e : Expr s) : Bool :=
  decide (e.bound < 2^w) && (decide (∀ i, e.deg i ≤ d i) && PackedSignCertificate.checkBox d w e.value)

/-- Use a separate integer evaluator with the same coefficient and degree bounds. -/
def checkNonnegativeAtWith (d : Fin s → ℕ) (w : ℕ) (e : Expr s) (f : (Fin s → ℤ) → ℤ) : Bool :=
  decide (e.bound < 2^w) && (decide (∀ i, e.deg i ≤ d i) && PackedSignCertificate.checkBox d w f)

/-- Check just the coefficient height and individual degree limits. -/
def checkBounds (d : Fin s → ℕ) (w : ℕ) (e : Expr s) : Bool :=
  decide (e.bound < 2^w) && decide (∀ i, e.deg i ≤ d i)

theorem checkNonnegativeAtWith_zero_of_bounds (d : Fin s → ℕ) (w : ℕ) (e : Expr s)
    (h : checkBounds d w e = true) : checkNonnegativeAtWith d w e (fun _ => 0) = true := by
  have hs : PackedSignCertificate.checkBox d w (fun _ => 0) = true := by
    simp [PackedSignCertificate.checkBox,PackedSignCertificate.checkValue]
  simpa only [checkNonnegativeAtWith,checkBounds,hs,Bool.and_true] using h

private theorem coeff_nonneg_of_box_test (d : Fin s → ℕ) (w : ℕ) (e : Expr s)
    (hw : e.bound < 2^w) (hd : ∀ i, e.deg i ≤ d i) (he : PackedSignCertificate.checkBox d w e.value = true)
    (m : Fin s →₀ ℕ) : 0 ≤ e.poly.coeff m := by
  have hc (m : Fin s →₀ ℕ) : |e.poly.coeff m| < (2:ℤ)^w :=
    (abs_coeff_le e.size m).trans_lt (by exact_mod_cast hw)
  exact PackedSignCertificate.nonneg_coeff_of_box d w e.poly (fun i => (e.degree i).trans (hd i)) hc
    (by simpa only [Expr.eval_poly] using he) m

private theorem coeff_nonneg_of_check (w : ℕ) (e : Expr s) (h : checkNonnegative w e = true)
    (m : Fin s →₀ ℕ) : 0 ≤ e.poly.coeff m := by
  simp only [checkNonnegative,Bool.and_eq_true,decide_eq_true_eq] at h
  exact coeff_nonneg_of_box_test _ w e h.1 (fun _ => le_rfl) h.2 m

private theorem coeff_nonneg_of_checkAt (d : Fin s → ℕ) (w : ℕ) (e : Expr s)
    (h : checkNonnegativeAt d w e = true) (m : Fin s →₀ ℕ) : 0 ≤ e.poly.coeff m := by
  simp only [checkNonnegativeAt,Bool.and_eq_true,decide_eq_true_eq] at h
  exact coeff_nonneg_of_box_test d w e h.1 h.2.1 h.2.2 m

private theorem nonneg_of_nonneg_coeff (e : Expr s) (h : ∀ m, 0 ≤ e.poly.coeff m)
    (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i) : 0 ≤ e.value x := by
  rw [← Expr.eval₂_poly,e.poly.as_sum,map_sum]
  apply Finset.sum_nonneg
  intro m _
  simp only [MvPolynomial.eval₂Hom_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Int.coe_castRingHom]
  exact mul_nonneg (by exact_mod_cast h m)
    (Finset.prod_nonneg fun i _ => pow_nonneg (hx i) _)

/-- A checked expression is nonnegative on the nonnegative orthant. -/
theorem nonneg_of_checkNonnegative (w : ℕ) (e : Expr s) (h : checkNonnegative w e = true)
    (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i) : 0 ≤ e.value x :=
  nonneg_of_nonneg_coeff e (coeff_nonneg_of_check w e h) x hx

/-- The explicit-box sign checker is sound on the nonnegative orthant. -/
theorem nonneg_of_checkNonnegativeAt (d : Fin s → ℕ) (w : ℕ) (e : Expr s)
    (h : checkNonnegativeAt d w e = true) (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i) : 0 ≤ e.value x :=
  nonneg_of_nonneg_coeff e (coeff_nonneg_of_checkAt d w e h) x hx

/-- Correct integer evaluation is enough for the explicit-box sign checker. -/
theorem nonneg_of_checkNonnegativeAtWith (d : Fin s → ℕ) (w : ℕ) (e : Expr s) (f : (Fin s → ℤ) → ℤ)
    (hf : ∀ x, f x = e.value x) (h : checkNonnegativeAtWith d w e f = true)
    (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i) : 0 ≤ e.value x := by
  rw [funext hf] at h
  exact nonneg_of_checkNonnegativeAt d w e h x hx

/-- Separate the small degree-and-height calculation from the packed coefficients. -/
theorem nonneg_of_sliced_signs (d : Fin (s+1) → ℕ) (v w : ℕ) (r : Equiv.Perm (Fin (s+1)))
    (e : Expr (s+1)) (a : ℤ) (ha : 0 < a) (hw : a*(2:ℤ)^v ≤ (2:ℤ)^w)
    (hmeta : checkNonnegativeAtWith d v e (fun _ => 0) = true)
    (F : Fin (d (r.symm 0)+1) → (Fin s → ℤ) → ℤ)
    (hF : ∀ j z, F j z = a*(Polynomial.map (MvPolynomial.eval z) (PackedSignSlicing.univariate r e.poly)).coeff j.val)
    (hcheck : ∀ j, PackedSignCertificate.checkBox (d ∘ r.symm ∘ Fin.succ) w (F j) = true)
    (x : Fin (s+1) → ℝ) (hx : ∀ i, 0 ≤ x i) : 0 ≤ e.value x := by
  have h := hmeta
  simp only [checkNonnegativeAtWith,Bool.and_eq_true,decide_eq_true_eq] at h
  apply nonneg_of_nonneg_coeff e _ x hx
  exact PackedSignSlicing.nonneg_coeff_of_sliced_box d v w r e.poly a ha hw
    (fun i => (e.degree i).trans (h.2.1 i))
    (fun m => (abs_coeff_le e.size m).trans_lt (by exact_mod_cast h.1)) F hF hcheck

/-- An inverse Vandermonde certificate turns small-point integer evaluations into the sliced sign checks. -/
theorem nonneg_of_interpolation_signs (d : Fin (s+1) → ℕ) (v w : ℕ) (r : Equiv.Perm (Fin (s+1)))
    (e : Expr (s+1)) (a : ℤ) (ha : 0 < a) (hw : a*(2:ℤ)^v ≤ (2:ℤ)^w)
    (hmeta : checkNonnegativeAtWith d v e (fun _ => 0) = true)
    (W : Fin (d (r.symm 0)+1) → Fin (d (r.symm 0)+1) → ℤ) (hW : PackedSignSlicing.Interpolates W a)
    (f : (Fin (s+1) → ℤ) → ℤ) (hf : ∀ x, f x = e.value x)
    (hcheck : ∀ j, PackedSignCertificate.checkBox (d ∘ r.symm ∘ Fin.succ) w
      (fun z => PackedSignSlicing.weightedValue W j (fun t => f (PackedSignSlicing.sample r (t.val : ℤ) z))) = true)
    (x : Fin (s+1) → ℝ) (hx : ∀ i, 0 ≤ x i) : 0 ≤ e.value x := by
  have h := hmeta
  simp only [checkNonnegativeAtWith,Bool.and_eq_true,decide_eq_true_eq] at h
  refine nonneg_of_sliced_signs d v w r e a ha hw hmeta _ ?_ hcheck x hx
  intro j z
  simp_rw [hf,← Expr.eval_poly,PackedSignSlicing.sample_evaluation]
  exact PackedSignSlicing.weightedValue_eval W a hW _
    ((PackedSignSlicing.sample_degree r e.poly z).trans ((e.degree _).trans (h.2.1 _))) j

private theorem monotone_of_nonneg_coeff (e : Expr s) (h : ∀ m, 0 ≤ e.poly.coeff m)
    (x y : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i) (hxy : ∀ i, x i ≤ y i) : e.value x ≤ e.value y := by
  rw [← Expr.eval₂_poly, ← Expr.eval₂_poly, e.poly.as_sum, map_sum, map_sum]
  apply Finset.sum_le_sum
  intro m _
  simp only [MvPolynomial.eval₂Hom_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Int.coe_castRingHom]
  apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast h m)
  exact Finset.prod_le_prod (fun i _ => pow_nonneg (hx i) _)
    (fun i _ => pow_le_pow_left₀ (hx i) (hxy i) _)

/-- A checked expression is monotone in every coordinate on the nonnegative orthant. -/
theorem monotone_of_checkNonnegative (w : ℕ) (e : Expr s) (h : checkNonnegative w e = true)
    (x y : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i) (hxy : ∀ i, x i ≤ y i) : e.value x ≤ e.value y :=
  monotone_of_nonneg_coeff e (coeff_nonneg_of_check w e h) x y hx hxy

/-- The same monotonicity test with a supplied degree box. -/
theorem monotone_of_checkNonnegativeAt (d : Fin s → ℕ) (w : ℕ) (e : Expr s)
    (h : checkNonnegativeAt d w e = true) (x y : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hxy : ∀ i, x i ≤ y i) : e.value x ≤ e.value y :=
  monotone_of_nonneg_coeff e (coeff_nonneg_of_checkAt d w e h) x y hx hxy

/-- Correct integer evaluation also yields the componentwise monotonicity certificate. -/
theorem monotone_of_checkNonnegativeAtWith (d : Fin s → ℕ) (w : ℕ) (e : Expr s) (f : (Fin s → ℤ) → ℤ)
    (hf : ∀ x, f x = e.value x) (h : checkNonnegativeAtWith d w e f = true)
    (x y : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i) (hxy : ∀ i, x i ≤ y i) : e.value x ≤ e.value y := by
  rw [funext hf] at h
  exact monotone_of_checkNonnegativeAt d w e h x y hx hxy

/-- Absolute coefficient bound computed from the arithmetic expression. -/
abbrev Expr.coefficientBound (e : Expr s) : ℕ := e.bound

/-- Degree bound in one coordinate computed from the arithmetic expression. -/
abbrev Expr.coordinateDegree (e : Expr s) (i : Fin s) : ℕ := e.deg i

end OMA.MDO4.SectionExpression
