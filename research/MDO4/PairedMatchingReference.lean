import MDO4.PairedMatchingDiscriminant
import MDO4.RankTwoSupport
import MDO4.SpectralCubic

/-! An exact paired discriminant rules out the balanced principal-triangle reference score. -/
namespace OMA.MDO4.PairedMatchingReference

open Matrix PairedMatchingDiscriminant
open RelaxedOrders (permutation)
open scoped BigOperators

abbrev Points := Fin 8 → Fin 2 → ℂ

private def left (i : Fin 4) : Fin 8 := Fin.castAdd 4 i
private def right (i : Fin 4) : Fin 8 := Fin.natAdd 4 i

private def bipartite (P : Points) (p : Fin 24) : ℂ :=
  ∏ i, bracket P (left i) (right (permutation p i))

/-- The symmetric principal-triangle score, multiplied by 26. -/
def reference : Fin 24 → ℤ :=
  ![-64,-324,-324,-623,27,-12,-12,14,27,27,27,1,-623,-285,-324,27,14,27,-285,27,-623,-12,-285,14]

private def firstSet : Fin 6 → Four (Fin 8) :=
  ![![0,3,1,2],![0,3,4,5],![0,3,1,4],![0,3,2,5],![0,3,1,5],![0,3,2,4]]

private def secondSet : Fin 6 → Four (Fin 8) :=
  ![![6,7,4,5],![6,7,1,2],![6,7,2,5],![6,7,1,4],![6,7,2,4],![6,7,1,5]]

def expansion : Fin 6 → Fin 4 → List (Fin 24 × ℤ) :=
  ![![[⟨12,1⟩,⟨14,-1⟩,⟨18,-1⟩,⟨20,1⟩],[⟨1,1⟩,⟨4,-1⟩,⟨15,-1⟩,⟨17,1⟩],
      [⟨16,-1⟩,⟨17,1⟩,⟨22,1⟩,⟨23,-1⟩],[⟨2,-1⟩,⟨3,1⟩,⟨12,1⟩,⟨13,-1⟩]],
    ![[⟨3,1⟩,⟨5,-1⟩,⟨9,-1⟩,⟨11,1⟩],[⟨3,1⟩,⟨9,-1⟩],[⟨3,1⟩,⟨5,-1⟩],[⟨3,1⟩]],
    ![[⟨12,1⟩,⟨18,-1⟩],[⟨6,1⟩,⟨19,-1⟩],[⟨17,1⟩,⟨23,-1⟩],[⟨11,1⟩,⟨21,-1⟩]],
    ![[⟨12,1⟩,⟨18,-1⟩],[⟨2,1⟩,⟨23,-1⟩],[⟨13,1⟩,⟨19,-1⟩],[⟨3,1⟩,⟨22,-1⟩]],
    ![[⟨14,1⟩,⟨20,-1⟩],[⟨0,1⟩,⟨21,-1⟩],[⟨16,1⟩,⟨22,-1⟩],[⟨5,1⟩,⟨19,-1⟩]],
    ![[⟨14,1⟩,⟨20,-1⟩],[⟨8,1⟩,⟨22,-1⟩],[⟨15,1⟩,⟨21,-1⟩],[⟨9,1⟩,⟨23,-1⟩]]]

private def cell (P : Points) (j : Fin 6) : Fin 4 → ℂ :=
  let I := firstSet j
  let J := secondSet j
  ![firstPair P I * firstPair P J, firstPair P I * secondPair P J,
    secondPair P I * firstPair P J, secondPair P I * secondPair P J]

private def rightIndex : Fin 24 → Fin 4 → Fin 8 :=
  ![![4,5,6,7],![4,5,7,6],![4,6,5,7],![4,6,7,5],![4,7,5,6],![4,7,6,5],
    ![5,4,6,7],![5,4,7,6],![5,6,4,7],![5,6,7,4],![5,7,4,6],![5,7,6,4],
    ![6,4,5,7],![6,4,7,5],![6,5,4,7],![6,5,7,4],![6,7,4,5],![6,7,5,4],
    ![7,4,5,6],![7,4,6,5],![7,5,4,6],![7,5,6,4],![7,6,4,5],![7,6,5,4]]

private theorem right_eq : ∀ (p : Fin 24) (i : Fin 4), right (permutation p i) = rightIndex p i := by
  decide +kernel

private theorem left_eq : ∀ i : Fin 4, left i = (![0,1,2,3] : Fin 4 → Fin 8) i := by decide +kernel

private theorem reverse_bracket (P : Points) (a b : Fin 8) :
    bracket P a b = -bracket P b a := by
  unfold bracket
  ring

private theorem bracket_relation (P : Points) (a b c d : Fin 8) :
    bracket P a b * bracket P c d = bracket P a c * bracket P b d - bracket P a d * bracket P b c := by
  unfold bracket
  ring

private theorem cell_expansion (P : Points) (j : Fin 6) (k : Fin 4) :
    cell P j k = ((expansion j k).map (fun r => (r.2 : ℂ) * bipartite P r.1)).sum := by
  fin_cases j <;> fin_cases k
  all_goals
    simp only [cell,firstSet,secondSet,firstPair,secondPair,expansion,
      Matrix.cons_val_succ',Matrix.cons_val_zero',Matrix.cons_val]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bipartite,
      Fin.prod_univ_four,left_eq,right_eq,rightIndex,Matrix.cons_val]
    norm_num
  · linear_combination (bracket P 1 2 * bracket P 4 5) * bracket_relation P 0 3 6 7
      + (bracket P 0 6 * bracket P 3 7 - bracket P 0 7 * bracket P 3 6) * bracket_relation P 1 2 4 5
  · rw [reverse_bracket P 6 4,reverse_bracket P 7 5]; linear_combination (bracket P 1 2 * bracket P 5 7) * bracket_relation P 0 3 4 6
      + (bracket P 0 4 * bracket P 3 6 - bracket P 0 6 * bracket P 3 4) * bracket_relation P 1 2 5 7
  · rw [reverse_bracket P 3 2]; linear_combination -(bracket P 2 3 * bracket P 4 5) * bracket_relation P 0 1 6 7
      - (bracket P 0 6 * bracket P 1 7 - bracket P 0 7 * bracket P 1 6) * bracket_relation P 2 3 4 5
  · rw [reverse_bracket P 3 2,reverse_bracket P 6 4,reverse_bracket P 7 5]; linear_combination -(bracket P 2 3 * bracket P 5 7) * bracket_relation P 0 1 4 6
      - (bracket P 0 4 * bracket P 1 6 - bracket P 0 6 * bracket P 1 4) * bracket_relation P 2 3 5 7
  · linear_combination (bracket P 1 2 * bracket P 6 7) * bracket_relation P 0 3 4 5
      + (bracket P 0 4 * bracket P 3 5 - bracket P 0 5 * bracket P 3 4) * bracket_relation P 1 2 6 7
  · rw [reverse_bracket P 6 1,reverse_bracket P 7 2]; linear_combination (bracket P 1 6 * bracket P 2 7) * bracket_relation P 0 3 4 5
  · linear_combination (bracket P 0 4 * bracket P 3 5) * bracket_relation P 1 2 6 7
  · rw [reverse_bracket P 6 1,reverse_bracket P 7 2]; ring
  · linear_combination (bracket P 1 4 * bracket P 2 5) * bracket_relation P 0 3 6 7
  · rw [reverse_bracket P 6 2,reverse_bracket P 7 5]; linear_combination (bracket P 1 4 * bracket P 2 6) * bracket_relation P 0 3 5 7
  · linear_combination (bracket P 3 4 * bracket P 2 5) * bracket_relation P 0 1 6 7
  · rw [reverse_bracket P 6 2,reverse_bracket P 7 5]; linear_combination (bracket P 3 4 * bracket P 2 6) * bracket_relation P 0 1 5 7
  · linear_combination (bracket P 2 5 * bracket P 1 4) * bracket_relation P 0 3 6 7
  · rw [reverse_bracket P 6 1,reverse_bracket P 7 4]; linear_combination (bracket P 2 5 * bracket P 1 6) * bracket_relation P 0 3 4 7
  · linear_combination (bracket P 3 5 * bracket P 1 4) * bracket_relation P 0 2 6 7
  · rw [reverse_bracket P 6 1,reverse_bracket P 7 4]; linear_combination (bracket P 3 5 * bracket P 1 6) * bracket_relation P 0 2 4 7
  · linear_combination (bracket P 1 5 * bracket P 2 4) * bracket_relation P 0 3 6 7
  · rw [reverse_bracket P 6 2,reverse_bracket P 7 4]; linear_combination (bracket P 1 5 * bracket P 2 6) * bracket_relation P 0 3 4 7
  · linear_combination (bracket P 3 5 * bracket P 2 4) * bracket_relation P 0 1 6 7
  · rw [reverse_bracket P 6 2,reverse_bracket P 7 4]; linear_combination (bracket P 3 5 * bracket P 2 6) * bracket_relation P 0 1 4 7
  · linear_combination (bracket P 2 4 * bracket P 1 5) * bracket_relation P 0 3 6 7
  · rw [reverse_bracket P 6 1,reverse_bracket P 7 5]; linear_combination (bracket P 2 4 * bracket P 1 6) * bracket_relation P 0 3 5 7
  · linear_combination (bracket P 3 4 * bracket P 1 5) * bracket_relation P 0 2 6 7
  · rw [reverse_bracket P 6 1,reverse_bracket P 7 5]; linear_combination (bracket P 3 4 * bracket P 1 6) * bracket_relation P 0 2 5 7

private theorem sum_re (P : Points) (l : List (Fin 24 × ℤ)) :
    (((l.map fun r => (r.2 : ℂ) * bipartite P r.1)).sum).re =
      (l.map fun r => (r.2 : ℝ) * (bipartite P r.1).re).sum := by
  induction l with
  | nil => simp
  | cons r l ih => simp [Complex.add_re, Complex.mul_re, ih]

def cellValue (h : Fin 24 → ℝ) (j : Fin 6) (k : Fin 4) : ℝ :=
  ((expansion j k).map fun r => (r.2 : ℝ) * h r.1).sum

def rectangleValue (h : Fin 24 → ℝ) (j : Fin 6) : ℝ :=
  cellValue h j 1 * cellValue h j 2 - cellValue h j 0 * cellValue h j 3

def scoreDiscriminant (h : Fin 24 → ℝ) : ℝ :=
  discriminant (rectangleValue h 0 * rectangleValue h 1)
    (rectangleValue h 2 * rectangleValue h 3) (rectangleValue h 4 * rectangleValue h 5)

/-- The fixed paired discriminant expressed in the original twenty-four score coordinates. -/
theorem nonneg_of_rank_two (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.rank ≤ 2) :
    0 ≤ scoreDiscriminant (fun p => (SpectralCubic.products A p).re) := by
  obtain ⟨L,R,rfl⟩ := RankTwoSupport.exists_two_factors A hA
  let P : Points := Fin.append L (fun j => ![-R 1 j,R 0 j])
  have hB (i j : Fin 4) : bracket P (left i) (right j) = (L*R) i j := by
    have hleft : P (left i) = L i := Fin.append_left (n := 4) L (fun j => ![-R 1 j,R 0 j]) i
    have hright : P (right j) = ![-R 1 j,R 0 j] := Fin.append_right (m := 4) L (fun j => ![-R 1 j,R 0 j]) j
    rw [bracket,hleft,hright]
    simp [Matrix.mul_apply,Fin.sum_univ_two]
  let h (p : Fin 24) := (SpectralCubic.products (L*R) p).re
  have he (j k) : (cell P j k).re = cellValue h j k := by
    rw [cell_expansion,sum_re]
    simp only [cellValue, h, bipartite, hB, SpectralCubic.products]
  have hr (j : Fin 6) : rectangle P (firstSet j) (secondSet j) = rectangleValue h j := by
    change (cell P j 1).re*(cell P j 2).re-(cell P j 0).re*(cell P j 3).re = _
    simp only [he,rectangleValue]
  have hp := nonneg P 0 3 6 7 1 2 4 5
  let r (j : Fin 6) := rectangle P (firstSet j) (secondSet j)
  change 0 ≤ discriminant (r 0*r 1) (r 2*r 3) (r 4*r 5) at hp
  simpa only [r,hr,scoreDiscriminant] using hp

private def referenceCell (j : Fin 6) (k : Fin 4) : ℤ :=
  ((expansion j k).map fun r => r.2 * reference r.1).sum

private theorem cell_reference (j : Fin 6) (k : Fin 4) :
    cellValue (fun p => (reference p : ℝ)/26) j k = (referenceCell j k : ℝ)/26 := by
  unfold cellValue referenceCell
  generalize expansion j k = l
  induction l with
  | nil => simp
  | cons r l ih => simp only [List.map_cons,List.sum_cons,Int.cast_add,Int.cast_mul]; rw [ih]; ring

private def referenceRectangle (j : Fin 6) : ℤ :=
  referenceCell j 1 * referenceCell j 2 - referenceCell j 0 * referenceCell j 3

private theorem rectangle_reference (j : Fin 6) :
    rectangleValue (fun p => (reference p : ℝ)/26) j = (referenceRectangle j : ℝ)/26^2 := by
  simp only [rectangleValue,cell_reference,referenceRectangle,Int.cast_sub,Int.cast_mul]
  ring

private theorem exact_rectangles :
    referenceRectangle = ![-305383,299,3887,-8788,-3887,8281] := by decide +kernel

/-- The balanced rational score has strictly negative paired discriminant. -/
theorem reference_discriminant : scoreDiscriminant (fun p => (reference p : ℝ)/26) = -(1156923/64) := by
  simp only [scoreDiscriminant,rectangle_reference,exact_rectangles,Matrix.cons_val]
  norm_num [discriminant]

/-- The rational reference score of row 10 has no rank-at-most-two matching lift. -/
theorem reference_no_lift (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.rank ≤ 2) :
    ¬ ∀ p, (SpectralCubic.products A p).re = (reference p : ℝ)/26 := by
  intro h
  have hp := nonneg_of_rank_two A hA
  rw [funext h,reference_discriminant] at hp
  norm_num at hp

end OMA.MDO4.PairedMatchingReference
