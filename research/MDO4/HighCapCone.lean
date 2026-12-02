import MDO4.DoubleDCFHighParameters
import MDO4.ProjectiveSection

/-! A positive high-cap numerator from its t-squared term and genuine projected costs. -/
namespace OMA.MDO4.HighCapCone

open SectionExpression (Expr)
open SectionPolynomial (Term value)
open FiveChamberCertificate (constant coordinate sub)
open DoubleDCFHighParameters (HighChart original enlarged)
open LaurentSection (scalarProduct)

variable {k : ℕ}

set_option maxRecDepth 28000
set_option maxHeartbeats 8000000

def powers (d : Fin 4 → ℕ) : Fin 8 → ℕ := ![0,d 0,d 1,0,0,d 2,d 3,0]

structure Certificate (k : ℕ) where
  targetPowers : Fin 4 → ℕ
  costPowers : Fin k → Fin 4 → ℕ
  multiplier : ℕ
  radix : ℕ
  weights : List (Fin k × List ℕ)

def costExpr (c : Certificate k) (g : Fin k → List (Term 6)) (j : Fin k) : Expr 6 :=
  LaurentSection.cleared enlarged (powers (c.costPowers j)) (g j)

private def weighted (c : Certificate k) (g : Fin k → List (Term 6)) :
    List (Fin k × List ℕ) → Expr 6
  | [] => constant 0
  | (i,ws) :: rest =>
    .add (.mul (.table (ProjectiveSection.natTable c.radix ws)) (costExpr c g i)) (weighted c g rest)

def residual (c : Certificate k) (q : List (Term 6)) (g : Fin k → List (Term 6)) : Expr 6 :=
  sub (.mul (constant c.multiplier) (LaurentSection.cleared original (powers c.targetPowers) q))
    (.add (.mul (constant c.multiplier) (.mul (coordinate 1) (coordinate 1))) (weighted c g c.weights))

private theorem scale_pos {x p z : Fin 6 → ℝ} (h : HighChart x p z) (d : Fin 4 → ℕ) :
    0 < scalarProduct original z (powers d) :=
  DoubleDCFHighParameters.scale_pos_of_coordinates z h.nonneg h.firstPos h.excessPos _ _ _ _

private theorem cost_nonneg (c : Certificate k) (g : Fin k → List (Term 6))
    (hb : ∀ j t, t ∈ g j → LaurentSection.termBound enlarged (powers (c.costPowers j)) t)
    {x p z : Fin 6 → ℝ} (h : HighChart x p z)
    (hg : ∀ i, 0 ≤ value p (g i)) (j : Fin k) : 0 ≤ (costExpr c g j).value z := by
  rw [costExpr,LaurentSection.cleared_value enlarged _ _ p z h.enlarged_rep (hb j)]
  have same : enlarged.factor = original.factor := rfl
  have he : scalarProduct enlarged z (powers (c.costPowers j)) = scalarProduct original z (powers (c.costPowers j)) := by
    unfold scalarProduct
    rw [same]
  rw [he]
  have hs := scale_pos h (c.costPowers j)
  exact mul_nonneg hs.le (hg j)

private theorem weighted_nonneg (c : Certificate k) (g : Fin k → List (Term 6))
    {z : Fin 6 → ℝ} (hz : ∀ i, 0 ≤ z i) (hg : ∀ j, 0 ≤ (costExpr c g j).value z)
    (l : List (Fin k × List ℕ)) : 0 ≤ (weighted c g l).value z := by
  induction l with
  | nil => simp [weighted]
  | cons pair rest ih =>
    obtain ⟨i,ws⟩ := pair
    exact add_nonneg (mul_nonneg (SectionPolynomial.value_nonneg z hz _
      (ProjectiveSection.natTable_nonneg c.radix ws)) (hg i)) ih

theorem positive (c : Certificate k) (q : List (Term 6)) (g : Fin k → List (Term 6))
    (hq : ∀ t ∈ q, LaurentSection.termBound original (powers c.targetPowers) t)
    (hb : ∀ j t, t ∈ g j → LaurentSection.termBound enlarged (powers (c.costPowers j)) t)
    (hm : 0 < c.multiplier) (box : Fin 6 → ℕ) (width : ℕ)
    (hs : SectionExpression.checkNonnegativeAt box width (residual c q g) = true)
    {x p z : Fin 6 → ℝ} (h : HighChart x p z) (hg : ∀ j, 0 ≤ value p (g j)) :
    0 < value x q := by
  have hr := SectionExpression.nonneg_of_checkNonnegativeAt box width _ hs z h.nonneg
  have he := LaurentSection.cleared_value original _ q x z h.original_rep hq
  have hw := weighted_nonneg c g h.nonneg (cost_nonneg c g hb h hg) c.weights
  have hm' : (0:ℝ) < c.multiplier := by exact_mod_cast hm
  have ha := mul_pos hm' (mul_pos h.firstPos h.firstPos)
  simp only [residual,FiveChamberCertificate.sub_value,Expr.value,FiveChamberCertificate.coordinate_value,
    FiveChamberCertificate.constant_value,Int.cast_natCast,he] at hr
  exact (mul_pos_iff_of_pos_left (scale_pos h c.targetPowers)).1
    ((mul_pos_iff_of_pos_left hm').1 (by linarith only [hw,ha,hr]))

end OMA.MDO4.HighCapCone
