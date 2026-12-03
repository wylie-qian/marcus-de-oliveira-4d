import MDO4.UnitIntervalCone
import MDO4.MixedCapParameters

/-! The low-cap check computes the remainder instead of taking a remainder table. -/
namespace OMA.MDO4.CompactMixedCapLowCore

open SectionPolynomial (Term value)
open SectionExpression (Expr)
open FiveChamberCertificate (constant sub constant_value sub_value)
open ProjectiveSection (natTable)

variable {s k : ℕ}

/-- Drop the final coordinate and select its given exponent. -/
def slice (d : ℕ) (p : List (Term (s+1))) : List (Term s) :=
  p.filterMap (fun t => if t.powers (Fin.last s) = d then some ⟨t.coefficient, t.powers ∘ Fin.castSucc⟩ else none)

theorem value_split {R : Type*} [CommRing R] (p : List (Term (s+1))) (x : Fin (s+1) → R)
    (h : ∀ t ∈ p, t.powers (Fin.last s) ≤ 2) :
    value x p = value (x ∘ Fin.castSucc) (slice 0 p) +
      x (Fin.last s) * value (x ∘ Fin.castSucc) (slice 1 p) +
      x (Fin.last s)^2 * value (x ∘ Fin.castSucc) (slice 2 p) := by
  induction p with
  | nil => simp [slice, value]
  | cons t p ih =>
    have ht := h t List.mem_cons_self
    have hp := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    have he : t.powers (Fin.last s) = 0 ∨ t.powers (Fin.last s) = 1 ∨ t.powers (Fin.last s) = 2 := by omega
    rcases he with d | d | d <;> simp [slice, value, Fin.prod_univ_castSucc, d] at hp ⊢ <;>
      rw [hp] <;> ring

def numerator (D : ℕ) (p : List (Term 5)) : List (Term 5) :=
  p.flatMap fun t => (List.range (D-PrincipalNumerator.freeDegree t+1)).map fun i =>
    ⟨t.coefficient * ((D-PrincipalNumerator.freeDegree t).choose i : ℤ),
      fun j => t.powers j + if j < 2 then i else 0⟩

structure Certificate (k : ℕ) where
  scale : ℕ
  radix : ℕ
  weights : List (Fin k × List ℕ)

private def combination (c : Certificate k) (g : Fin k → Expr s) : List (Fin k × List ℕ) → Expr s
  | [] => constant 0
  | (j, w) :: rest => .add (.mul (.table (natTable c.radix w)) (g j)) (combination c g rest)

def residual (upper : Bool) (i : Fin s) (g : Fin k → List (Term s)) (p : List (Term s))
    (c : Certificate k) : Expr s :=
  let tr := UnitIntervalCone.transform upper i
  sub (.mul (constant c.scale) (tr p)) (combination c (fun j => tr (g j)) c.weights)

private theorem combination_nonneg (c : Certificate k) (g : Fin k → Expr s)
    (x : Fin s → ℝ) (hx : ∀ i, 0 ≤ x i) (hg : ∀ j, 0 ≤ (g j).value x)
    (terms : List (Fin k × List ℕ)) : 0 ≤ (combination c g terms).value x := by
  induction terms with
  | nil => simp [combination]
  | cons t terms ih =>
    obtain ⟨j,w⟩ := t
    exact add_nonneg (mul_nonneg (SectionPolynomial.value_nonneg x hx _
      (ProjectiveSection.natTable_nonneg c.radix w)) (hg j)) ih

theorem nonneg (i : Fin s) (g : Fin k → List (Term s)) (p : List (Term s))
    (c : Bool → Certificate k) (box : Bool → Fin s → ℕ) (width : Bool → ℕ)
    (hm : ∀ upper, 0 < (c upper).scale)
    (h : ∀ upper, SectionExpression.checkNonnegativeAt (box upper) (width upper)
      (residual upper i g p (c upper)) = true)
    (x : Fin s → ℝ) (hx : ∀ j, 0 ≤ x j) (hg : ∀ j, 0 ≤ value x (g j)) : 0 ≤ value x p := by
  obtain ⟨upper,y,hy,hval⟩ := UnitIntervalCone.cover i x hx
  have hr := SectionExpression.nonneg_of_checkNonnegativeAt _ _ _ (h upper) y hy
  have hc := combination_nonneg (c upper)
    (fun j => UnitIntervalCone.transform upper i (g j)) y hy
    (fun j => (hval _).2 (hg j)) (c upper).weights
  have hscale : (0 : ℝ) < (c upper).scale := by exact_mod_cast hm upper
  simp only [residual,sub_value,Expr.value,constant_value,Int.cast_natCast] at hr
  exact (hval p).1 ((mul_nonneg_iff_of_pos_left hscale).mp (by linarith only [hr,hc]))

end OMA.MDO4.CompactMixedCapLowCore
