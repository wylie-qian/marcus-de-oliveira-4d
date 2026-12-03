import MDO4.SectionExpression

/-! Evaluate all words in a packed row by shifts rather than large powers and products. -/
namespace OMA.MDO4.PairedPackedValue

open SectionExpression (Expr checkNonnegativeAtWith checkNonnegativeAt)
open PackedSignCertificate (place)

variable {s : ℕ}

private def point (d : Fin s → ℕ) (w : ℕ) (i : Fin s) : ℤ :=
  Nat.shiftLeft 1 ((w+1)*place d i)

private def exponent (d : Fin s → ℕ) (t : SectionPolynomial.Term s) : ℕ :=
  ((List.finRange s).map fun i => place d i*t.powers i).sum

private def table (d : Fin s → ℕ) (w : ℕ) : List (SectionPolynomial.Term s) → ℤ
  | [] => 0
  | t :: l => t.coefficient * (Nat.shiftLeft 1 ((w+1)*exponent d t) : ℕ) + table d w l

private theorem shift_eq (n : ℕ) : ((Nat.shiftLeft 1 n : ℕ) : ℤ) = (2:ℤ)^n := by
  change ((1 <<< n : ℕ) : ℤ) = (2:ℤ)^n
  rw [Nat.shiftLeft_eq,one_mul,Nat.cast_pow,Nat.cast_ofNat]

private theorem table_eq (d : Fin s → ℕ) (w : ℕ) (l : List (SectionPolynomial.Term s)) :
    table d w l = SectionPolynomial.value (point d w) l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    have h : exponent d t = ∑ i, place d i*t.powers i := by
      simp only [exponent,← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
    simp only [SectionPolynomial.value,table,ih,point,shift_eq,Int.cast_id,h,
      Finset.mul_sum,← Finset.prod_pow_eq_pow_sum,← pow_mul,Nat.mul_assoc]

/-- The same integer evaluation as `Expr.value`, specialized to the sign mask point. -/
def value (d : Fin s → ℕ) (w : ℕ) : Expr s → ℤ
  | .table l => table d w l
  | .add a b => value d w a + value d w b
  | .mul a b => value d w a * value d w b
  | .neg a => -value d w a

private theorem value_eq (d : Fin s → ℕ) (w : ℕ) (e : Expr s) : value d w e = e.value (point d w) := by
  induction e with
  | table l => exact table_eq d w l
  | add a b ha hb => simp only [value,Expr.value,ha,hb]
  | mul a b ha hb => simp only [value,Expr.value,ha,hb]
  | neg a ha => simp only [value,Expr.value,ha]

def check (d : Fin s → ℕ) (w : ℕ) (e : Expr s) : Bool :=
  checkNonnegativeAtWith d w e fun _ => value d w e

theorem check_eq (d : Fin s → ℕ) (w : ℕ) (e : Expr s) :
    check d w e = checkNonnegativeAt d w e := by
  simp only [check,checkNonnegativeAtWith,checkNonnegativeAt,PackedSignCertificate.checkBox,value_eq]
  rfl

end OMA.MDO4.PairedPackedValue
