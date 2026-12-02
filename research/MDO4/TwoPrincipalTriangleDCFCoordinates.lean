import MDO4.TwoPrincipalTriangleDCFData

/-! The rational-coordinate formulas of the six reciprocal charts. -/

namespace OMA.MDO4.TwoPrincipalTriangleDCFCoordinates

open Matrix
open LaurentSection (Represents scalarProduct)
open TwoPrincipalTriangleDCFData
open SectionExpression (Expr)
open FiveChamberCertificate (constant_value coordinate_value sub_value)
open FiveChamberCoordinates (power_value)
open scoped BigOperators

noncomputable section

def A (z : Fin 6 → ℝ) := 1+z 0
def T (z : Fin 6 → ℝ) := 1+z 1
def V (z : Fin 6 → ℝ) := 1+z 2
def S (z : Fin 6 → ℝ) := (A z)^2*T z
def W (z : Fin 6 → ℝ) := S z-1
def J (z : Fin 6 → ℝ) := S z-z 1
def E (z : Fin 6 → ℝ) := 1+z 4
def F (z : Fin 6 → ℝ) := 1+z 5

def evaluatedFactors (z : Fin 6 → ℝ) : Fin 19 → ℝ :=
  ![z 0,z 1,z 2,z 3,z 4,z 5,A z,T z,V z,S z,W z,J z,E z,F z,
    1+T z*z 2,z 1+T z*z 2,A z+z 2,z 1+S z*z 2,J z+S z*z 2]

private theorem factors_eval (z : Fin 6 → ℝ) (i : Fin 19) :
    (factors i).value z = evaluatedFactors z i := by
  fin_cases i <;>
    norm_num [factors,evaluatedFactors,A,T,V,S,W,J,E,F,aDen,bDen,cDen,mixedDen,smallSlack,
      largeDifference,activeDen,passiveDen,Expr.value,constant_value,coordinate_value,
      sub_value,power_value,Matrix.cons_val_zero',Matrix.cons_val_succ']

theorem factors_nonneg (z : Fin 6 → ℝ) (hz : ∀ i, 0 ≤ z i) (i : Fin 19) :
    0 ≤ (factors i).value z := by
  rw [factors_eval]
  have hs : 1 ≤ (A z)^2 := by
    unfold A
    nlinarith only [hz 0,sq_nonneg (z 0)]
  have ht : T z ≤ S z := by
    exact le_mul_of_one_le_left (add_nonneg zero_le_one (hz 1)) hs
  have hT : 1 ≤ T z := le_add_of_nonneg_right (hz 1)
  have hW : 0 ≤ W z := sub_nonneg.mpr (hT.trans ht)
  have hJ : 0 < J z := sub_pos.mpr ((lt_add_of_pos_left (z 1) zero_lt_one).trans_le ht)
  have h0 := hz 0
  have h1 := hz 1
  have h2 := hz 2
  have h3 := hz 3
  have h4 := hz 4
  have h5 := hz 5
  fin_cases i <;> first
  | apply hz
  | exact hW
  | exact hJ.le
  | simp only [evaluatedFactors,A,T,V,S,E,F,Matrix.cons_val_zero',Matrix.cons_val_succ']
    positivity

def numeratorValue (j : Fin 6) (z : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![
   ![1,1,W z,z 3,z 4*W z,z 5*W z],
   ![1,1,V z*W z,z 3,z 4*V z*W z,z 5*W z],
   ![1,1,V z*W z,z 3,z 4*V z*W z,z 5*V z*W z],
   ![A z,z 1,1,z 3,z 4,z 5],
   ![A z,z 1,A z*V z,z 3,z 4*A z*V z,z 5],
   ![A z,z 1,A z*V z,z 3,z 4*A z*V z,z 5*A z*V z]] j

def denominatorValue (j : Fin 6) (z : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![
   ![A z,A z*T z,A z*T z*V z,1,S z,S z],
   ![A z,A z*T z,A z*(1+T z*z 2),1,z 1*A z*E z,S z],
   ![A z,A z*T z,A z,1,A z*E z*(z 1+T z*z 2),z 2*A z*F z],
   ![1,A z*T z,T z*(A z+z 2),1,T z,T z],
   ![1,A z*T z,(z 1+S z*z 2),1,J z*E z,T z],
   ![1,A z*T z,z 1,1,E z*(J z+S z*z 2),z 1*z 2*F z]] j

set_option maxRecDepth 30000 in
set_option maxHeartbeats 55000000 in
private theorem numerator_eval (j : Fin 6) (z : Fin 6 → ℝ) (i : Fin 6) :
    scalarProduct (chart j) z ((chart j).numerator i) = numeratorValue j z i := by
  simp only [scalarProduct,chart,factors_eval]
  fin_cases j <;> fin_cases i <;> norm_num [numeratorValue,numerators,evaluatedFactors,Fin.prod_univ_succ,
    Matrix.cons_val_zero',Matrix.cons_val_succ'] <;> ring

set_option maxRecDepth 30000 in
set_option maxHeartbeats 55000000 in
private theorem denominator_eval (j : Fin 6) (z : Fin 6 → ℝ) (i : Fin 6) :
    scalarProduct (chart j) z ((chart j).denominator i) = denominatorValue j z i := by
  simp only [scalarProduct,chart,factors_eval]
  fin_cases j <;> fin_cases i <;> norm_num [denominatorValue,denominators,evaluatedFactors,Fin.prod_univ_succ,
    Matrix.cons_val_zero',Matrix.cons_val_succ'] <;> ring

theorem represents (j : Fin 6) (x z : Fin 6 → ℝ) (hD : ∀ i, 0 < denominatorValue j z i)
    (he : ∀ i, x i * denominatorValue j z i = numeratorValue j z i) :
    Represents (chart j) x z :=
  ⟨fun i => (denominator_eval j z i).symm ▸ hD i, fun i => by
    rw [denominator_eval,numerator_eval]
    exact he i⟩

end

end OMA.MDO4.TwoPrincipalTriangleDCFCoordinates
