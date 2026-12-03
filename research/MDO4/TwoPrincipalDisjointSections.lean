import MDO4.DisjointOrderedHead
import MDO4.PrincipalCrossedSectionChecks
import MDO4.PrincipalCrossedGroups
import MDO4.ThreePrincipalPairFullSupport
import MDO4.DisjointConeGenerators
import MDO4.DisjointCone24Part1
import MDO4.DisjointCone24Part2
import MDO4.DisjointCone24Part3
import MDO4.DisjointCone24Part4
import MDO4.DisjointCone24Part5
import MDO4.DisjointCone28Part1
import MDO4.DisjointCone28Part2
import MDO4.DisjointCone28Part3
import MDO4.DisjointCone28Part4
import MDO4.DisjointCone28Part5
import MDO4.DisjointCone28Part6

/-! Exact budgets on the two full disjoint supports. -/

namespace OMA.MDO4.DisjointMixedProjection

open scoped BigOperators Matrix
open SectionExpression (Expr)
open SectionPolynomial (Term value)
open FiveChamberCertificate (constant coordinate constant_value coordinate_value)
open FiveChamberCoordinates (power power_value)
open ProjectiveSection (Represents homogeneousNumerator homogeneousNumerator_value)
open DisjointProjection (chart tail)

private def a : Expr 6 := coordinate 1
private def T : Expr 6 := coordinate 0
private def Z : Expr 6 := .add (constant 1) T

private def expression (rows : List (List (Term 5))) : Expr 6 :=
  rows.foldr (fun p e => .add (.table (SectionEmbedding.liftTable tail p)) (.mul T e)) (constant 0)

private theorem expression_nonneg (ps : List (List (Term 5))) (z : Fin 6 → ℝ) (ht : 0 ≤ z 0)
    (h : ∀ p ∈ ps, 0 ≤ value (z ∘ tail) p) : 0 ≤ (expression ps).value z := by
  induction ps with
  | nil => simp [expression]
  | cons p ps ih =>
    change 0 ≤ value z (SectionEmbedding.liftTable tail p)+T.value z*(expression ps).value z
    rw [SectionEmbedding.value_lift tail tail.injective,T,coordinate_value]
    exact add_nonneg (h _ List.mem_cons_self) (mul_nonneg ht (ih fun q hq => h _ (List.mem_cons_of_mem _ hq)))

private def total (L H M : ℕ) (head : List (Term 5)) (rest : List (List (Term 5))) : Expr 6 :=
  .mul (.mul (power a (L-H)) (power Z (L-M))) (expression (head :: rest))

def check (box : Fin 6 → ℕ) (w L H M : ℕ) (swap : Bool) (p : List (Term 6))
    (head : List (Term 5)) (rest : List (List (Term 5))) : Bool :=
  p.all (fun t => decide (∑ i, t.powers i ≤ L)) &&
    SectionExpression.checkMixedSlices box w (homogeneousNumerator (chart swap) L p) (total L H M head rest)

theorem positive (box : Fin 6 → ℕ) (w L H M : ℕ) (swap : Bool) (p : List (Term 6))
    (head : List (Term 5)) (rest : List (List (Term 5))) (h : check box w L H M swap p head rest = true)
    (x z : Fin 6 → ℝ) (hz : ∀ i, 0 ≤ z i) (ha : 0 < z 1) (rep : Represents (chart swap) x z)
    (hh : 0 < value (z ∘ tail) head) (hr : ∀ q ∈ rest, 0 ≤ value (z ∘ tail) q) : 0 < value x p := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  have he := SectionExpression.value_eq_of_checkMixedSlices box w _ _ h.2 z
  rw [homogeneousNumerator_value (chart swap) x z rep L p h.1] at he
  have hZ : 0 < Z.value z := by
    simp only [Z,T,Expr.value,constant_value,coordinate_value,Int.cast_one]
    exact add_pos_of_pos_of_nonneg zero_lt_one (hz 0)
  have H : 0 < (total L H M head rest).value z := by
    simp only [total,Expr.value,power_value,a,coordinate_value]
    apply mul_pos (mul_pos (pow_pos ha _) (pow_pos hZ _))
    change 0 < value z (SectionEmbedding.liftTable tail head)+T.value z*(expression rest).value z
    rw [SectionEmbedding.value_lift tail tail.injective,T,coordinate_value]
    exact add_pos_of_pos_of_nonneg hh (mul_nonneg (hz 0) (expression_nonneg rest z (hz 0) hr))
  exact (mul_pos_iff_of_pos_left (pow_pos rep.1 L)).mp (he ▸ H)

end OMA.MDO4.DisjointMixedProjection

/- Apply the two principal intervals to the given unitary on the full six-axis support. -/
namespace OMA.MDO4.DisjointSectionRow24

open SectionPolynomial (Term value)
open SixSectionData (axes terms)
open DisjointProjection (tail)
open DisjointOrderedHead (head)

set_option maxRecDepth 48000
set_option maxHeartbeats 48000000

private def rest : List (List (Term 5)) := [DisjointCone24Part1.p, DisjointCone24Part2.p, DisjointCone24Part3.p, DisjointCone24Part4.p, DisjointCone24Part5.p]

private theorem checked : DisjointMixedProjection.check ![8,10,3,3,2,2] 16 8 2 6 true (terms 24) head rest = true := by
  simp only [DisjointMixedProjection.check, SectionExpression.checkMixedSlices,
    Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i
    fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel⟩
  · intro k
    fin_cases k <;> decide +kernel

theorem evaluate_pos (U : SpectralOrbit.Unitary4) (x : Fin 6 → ℝ) (hx : ∀ i, 0 < x i)
    (hc : (∑ i, x i*BlockGapCoordinates.ordinaryCost (weight U) (axes 24 i)) <
      -BlockGapCoordinates.expectation (weight U) BlockGapCoordinates.exceptional) :
    0 < SectionBudget.evaluate x (SectionPolynomial.polynomial (terms 24)) := by
  obtain ⟨z,hz,ha,rep,hcost⟩ := DisjointProjection.parameters U true 2 (axes 24)
    (by decide +kernel) (by decide +kernel) x hx hc
  let y := z ∘ tail
  have hy (i) : 0 ≤ y i := hz (tail i)
  have h0 := DisjointOrderedHead.positive _ y hy ha hcost
  have hg := DisjointConeGenerators.nonneg (BudgetSymmetry.stabilizerUnitary 2 U) y hy hcost
  rw [SectionBudget.evaluate,SectionPolynomial.eval₂_polynomial]
  apply DisjointMixedProjection.positive ![8,10,3,3,2,2] 16 8 2 6 true _ head rest checked x z hz ha rep h0
  intro p hp
  simp only [rest,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact DisjointCone24Part1.nonneg y hy hg
  · exact DisjointCone24Part2.nonneg y hy hg
  · exact DisjointCone24Part3.nonneg y hy hg
  · exact DisjointCone24Part4.nonneg y hy hg
  · exact DisjointCone24Part5.nonneg y hy hg

end OMA.MDO4.DisjointSectionRow24

/- Apply the two principal intervals to the given unitary on the full six-axis support. -/
namespace OMA.MDO4.DisjointSectionRow28

open SectionPolynomial (Term value)
open SixSectionData (axes terms)
open DisjointProjection (tail)
open DisjointOrderedHead (head)

set_option maxRecDepth 48000
set_option maxHeartbeats 48000000

private def rest : List (List (Term 5)) := [DisjointCone28Part1.p, DisjointCone28Part2.p, DisjointCone28Part3.p, DisjointCone28Part4.p, DisjointCone28Part5.p, DisjointCone28Part6.p]

private theorem checked : DisjointMixedProjection.check ![9,11,3,3,2,2] 17 9 2 7 false (terms 28) head rest = true := by
  simp only [DisjointMixedProjection.check, SectionExpression.checkMixedSlices,
    Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro i
    fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel⟩
  · intro k
    fin_cases k <;> decide +kernel

theorem evaluate_pos (U : SpectralOrbit.Unitary4) (x : Fin 6 → ℝ) (hx : ∀ i, 0 < x i)
    (hc : (∑ i, x i*BlockGapCoordinates.ordinaryCost (weight U) (axes 28 i)) <
      -BlockGapCoordinates.expectation (weight U) BlockGapCoordinates.exceptional) :
    0 < SectionBudget.evaluate x (SectionPolynomial.polynomial (terms 28)) := by
  obtain ⟨z,hz,ha,rep,hcost⟩ := DisjointProjection.parameters U false 1 (axes 28)
    (by decide +kernel) (by decide +kernel) x hx hc
  let y := z ∘ tail
  have hy (i) : 0 ≤ y i := hz (tail i)
  have h0 := DisjointOrderedHead.positive _ y hy ha hcost
  have hg := DisjointConeGenerators.nonneg (BudgetSymmetry.stabilizerUnitary 1 U) y hy hcost
  rw [SectionBudget.evaluate,SectionPolynomial.eval₂_polynomial]
  apply DisjointMixedProjection.positive ![9,11,3,3,2,2] 17 9 2 7 false _ head rest checked x z hz ha rep h0
  intro p hp
  simp only [rest,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact DisjointCone28Part1.nonneg y hy hg
  · exact DisjointCone28Part2.nonneg y hy hg
  · exact DisjointCone28Part3.nonneg y hy hg
  · exact DisjointCone28Part4.nonneg y hy hg
  · exact DisjointCone28Part5.nonneg y hy hg
  · exact DisjointCone28Part6.nonneg y hy hg

end OMA.MDO4.DisjointSectionRow28

/- The two full disjoint-cone sections in the sparse two-principal family. -/
namespace OMA.MDO4.TwoPrincipalDisjointSections

open GaleNumeratorSection.Six (boundsCheck)
open GaleNumeratorSection.Six.Peeling (comparisonCheck)
open PrincipalCrossedCover (code code_injective)
open PrincipalCrossedGroups (RawBudget)
open SevenContactTarget (positiveSupport)
open SixSectionData (axes terms)

private def row : Fin 2 → Fin 103 := ![24,28]

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem bounds (i : Fin 2) : boundsCheck (row i) = true := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 36000 in
set_option maxHeartbeats 0 in
private theorem comparisons (i a : Fin 2) : comparisonCheck (row i) a = true := by
  fin_cases i <;> fin_cases a <;> decide +kernel

private theorem identity (i : Fin 2) : GaleNumeratorBudget.SectionIdentity (axes (row i))
    (fun x => SectionPolynomial.value x (terms (row i))) :=
  PrincipalCrossedSectionChecks.identity (row i) (bounds i) (comparisons i)

theorem budget : RawBudget (fun S => code S ∈ [6915,6732]) := by
  intro V A M μ x hA hμ hx hg hn hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with h | h
  · have hS : positiveSupport x = Finset.univ.map (axes 24) :=
      code_injective (h.trans (by decide +kernel))
    exact ThreePrincipalPairFullSupport.of_section 24 (identity 0) DisjointSectionRow24.evaluate_pos
      V A M μ x hA hμ hx hg hn hS
  · have hS : positiveSupport x = Finset.univ.map (axes 28) :=
      code_injective (h.trans (by decide +kernel))
    exact ThreePrincipalPairFullSupport.of_section 28 (identity 1) DisjointSectionRow28.evaluate_pos
      V A M μ x hA hμ hx hg hn hS

end OMA.MDO4.TwoPrincipalDisjointSections

