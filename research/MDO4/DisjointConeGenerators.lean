import MDO4.SixDisjointCosts

/-! Two DCF inequalities and the crossed factors from the same projected unitary. -/
namespace OMA.MDO4.DisjointConeGenerators

open SectionPolynomial (Term value)
open BlockGapCoordinates (ordinaryCost ordinaryCost_nonneg expectation exceptional)
open BudgetSymmetry (ordinaryCost_stabilizer exceptional_stabilizer stabilizerUnitary)

def generator : Fin 4 → List (Term 5) := ![[⟨1, ![0, 0, 0, 1, 0]⟩,
  ⟨1, ![0, 1, 0, 0, 0]⟩,
  ⟨-1, ![1, 1, 0, 1, 0]⟩],
  [⟨1, ![0, 0, 0, 0, 1]⟩,
  ⟨1, ![0, 0, 1, 0, 0]⟩,
  ⟨-1, ![1, 0, 1, 0, 1]⟩],
  [⟨1, ![0, 0, 0, 0, 0]⟩,
  ⟨1, ![0, 0, 0, 0, 1]⟩,
  ⟨1, ![0, 0, 0, 1, 0]⟩,
  ⟨1, ![0, 0, 0, 1, 1]⟩,
  ⟨1, ![1, 0, 0, 0, 0]⟩,
  ⟨-1, ![1, 0, 0, 1, 1]⟩],
  [⟨1, ![0, 0, 0, 0, 0]⟩,
  ⟨2, ![0, 0, 0, 0, 1]⟩,
  ⟨1, ![0, 0, 0, 0, 2]⟩,
  ⟨2, ![0, 0, 0, 1, 0]⟩,
  ⟨4, ![0, 0, 0, 1, 1]⟩,
  ⟨2, ![0, 0, 0, 1, 2]⟩,
  ⟨1, ![0, 0, 0, 2, 0]⟩,
  ⟨2, ![0, 0, 0, 2, 1]⟩,
  ⟨1, ![0, 0, 0, 2, 2]⟩,
  ⟨1, ![1, 0, 0, 0, 0]⟩,
  ⟨2, ![1, 0, 0, 0, 1]⟩,
  ⟨1, ![1, 0, 0, 0, 2]⟩,
  ⟨2, ![1, 0, 0, 1, 0]⟩,
  ⟨4, ![1, 0, 0, 1, 1]⟩,
  ⟨2, ![1, 0, 0, 1, 2]⟩,
  ⟨1, ![1, 0, 0, 2, 0]⟩,
  ⟨2, ![1, 0, 0, 2, 1]⟩,
  ⟨1, ![1, 0, 0, 2, 2]⟩,
  ⟨1, ![2, 0, 0, 0, 1]⟩,
  ⟨1, ![2, 0, 0, 0, 2]⟩,
  ⟨1, ![2, 0, 0, 1, 0]⟩,
  ⟨-1, ![2, 0, 0, 1, 2]⟩,
  ⟨1, ![2, 0, 0, 2, 0]⟩,
  ⟨-1, ![2, 0, 0, 2, 1]⟩,
  ⟨-2, ![2, 0, 0, 2, 2]⟩]]

theorem nonneg (U : SpectralOrbit.Unitary4) (x : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : (∑ i, x i*ordinaryCost (weight U) ((![0,3,5,9,10] : Fin 5 → Fin 13) i)) <
      -expectation (weight U) exceptional) (j : Fin 4) : 0 ≤ value x (generator j) := by
  let m := ordinaryCost (weight U)
  let limit := -expectation (weight U) exceptional
  have hm (i : Fin 13) : 0 ≤ m i := ordinaryCost_nonneg U i
  have H : x 0*m 0+x 1*m 3+x 2*m 5+x 3*m 9+x 4*m 10 < limit := by
    rw [Fin.sum_univ_five] at hc
    exact hc
  have hJ := FiveChamberCosts.dcf_nonneg U (hx 0) (hx 1) (hx 3)
    (by change x 0*m 0+x 1*m 3+x 3*m 9 < limit; linarith only [H,mul_nonneg (hx 2) (hm 5),mul_nonneg (hx 4) (hm 10)])
  have hK : 0 ≤ FiveChamberCosts.joint (x 0) (x 2) (x 4) := by
    apply FiveChamberCosts.dcf_nonneg (stabilizerUnitary 16 U) (hx 0) (hx 2) (hx 4)
    rw [exceptional_stabilizer,ordinaryCost_stabilizer,ordinaryCost_stabilizer,ordinaryCost_stabilizer]
    change x 0*m 0+x 2*m 5+x 4*m 10 < limit
    linarith only [H,mul_nonneg (hx 1) (hm 3),mul_nonneg (hx 3) (hm 9)]
  have hD := FiveChamberCosts.dff_pos U (hx 0) (hx 3) (hx 4)
    (by change x 0*m 0+x 3*m 9+x 4*m 10 < limit; linarith only [H,mul_nonneg (hx 1) (hm 3),mul_nonneg (hx 2) (hm 5)])
  have hP := SixDisjointCosts.spectral_pos_of_crossed (hx 0) (hx 3) (hx 4) hD
  have he : value x (generator j) = (![FiveChamberCosts.joint (x 0) (x 1) (x 3),
      FiveChamberCosts.joint (x 0) (x 2) (x 4),FiveChamberCosts.crossed (x 0) (x 3) (x 4),
      (1+x 3)*(1+x 4)*FiveFractionalBudget.spectralDff (x 0) (x 3) (x 4)] : Fin 4 → ℝ) j := by
    fin_cases j <;> norm_num [generator,value,Fin.prod_univ_five,Matrix.cons_val_two,Matrix.cons_val_three,
      Matrix.cons_val_four,FiveChamberCosts.joint,FiveChamberCosts.crossed,FiveFractionalBudget.spectralDff] <;> ring
  rw [he]
  fin_cases j
  · exact hJ
  · exact hK
  · exact hD.le
  · exact mul_nonneg (mul_nonneg (add_nonneg zero_le_one (hx 3)) (add_nonneg zero_le_one (hx 4))) hP.le

end OMA.MDO4.DisjointConeGenerators
