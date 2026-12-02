import MDO4.SixChamberProjection
import MDO4.PrincipalCharts
import MDO4.FiveCompleteSigns

/-! A projective coordinate for the eliminated principal block in two six-axis supports. -/
namespace OMA.MDO4.DisjointProjection

open scoped BigOperators Matrix
open SectionExpression (Expr)
open SectionPolynomial (Term value)
open FiveChamberCertificate (constant coordinate constant_value coordinate_value)
open FiveChamberCoordinates (power power_value)
open ProjectiveSection (Chart Represents)
open BlockGapCoordinates (ordinaryCost expectation exceptional)
open SpectralOrbit (Unitary4)

def pivot (swap : Bool) : Fin 6 := if swap then 1 else 0
def removed (swap : Bool) : Fin 6 := if swap then 0 else 1
def retained (swap : Bool) : Fin 5 ↪ Fin 6 :=
  ⟨![pivot swap,2,3,4,5],by cases swap <;> decide +kernel⟩

def tail : Fin 5 ↪ Fin 6 := ⟨Fin.succ,Fin.succ_injective 5⟩

private def a : Expr 6 := coordinate 1
private def T : Expr 6 := coordinate 0
private def Z : Expr 6 := .add (constant 1) T

def chart (swap : Bool) : Chart 6 :=
  let d := Expr.mul a Z
  let n := Expr.mul a d
  ⟨d,![if swap then T else n,if swap then n else T,
      .mul a (coordinate 2),.mul a (coordinate 3),.mul a (coordinate 4),.mul a (coordinate 5)]⟩

abbrev Budget (U : Unitary4) (x : Fin 5 → ℝ) : Prop :=
  (∑ i, x i*ordinaryCost (weight U) (FiveSectionData.axes 43 i)) < -expectation (weight U) exceptional

def axisPattern (swap : Bool) (axes : Fin 6 ↪ Fin 13) : Prop :=
  (axes (pivot swap) = 0 ∧ axes (removed swap) = 1 ∨ axes (pivot swap) = 1 ∧ axes (removed swap) = 0) ∧
  ∀ i, 2 ≤ i.val → 3 ≤ (axes i).val

instance (swap : Bool) (axes : Fin 6 ↪ Fin 13) : Decidable (axisPattern swap axes) := by
  unfold axisPattern
  infer_instance

theorem parameters (U : Unitary4) (swap : Bool) (r : Fin 24) (axes : Fin 6 ↪ Fin 13)
    (hr : ∀ i, ContactOrbitData.axis r (FiveSectionData.axes 43 i) = axes (retained swap i))
    (ha : axisPattern swap axes) (x : Fin 6 → ℝ) (hx : ∀ i, 0 < x i)
    (hc : (∑ i, x i*ordinaryCost (weight U) (axes i)) < -expectation (weight U) exceptional) :
    ∃ z, (∀ i, 0 ≤ z i) ∧ 0 < z 1 ∧ Represents (chart swap) x z ∧
      Budget (BudgetSymmetry.stabilizerUnitary r U) (z ∘ tail) := by
  let A := x (pivot swap)
  let B := x (removed swap)
  let u := 1-A*B
  have hp : pivot swap ≠ removed swap := by cases swap <;> decide
  obtain ⟨hu,hy,hc'⟩ := SixChamberProjection.projected_budget U axes (pivot swap) (removed swap) hp ha.1
    x (fun i => (hx i).le) hc
  have hu' : 0 < u := hu
  let y := SixChamberProjection.projected axes (removed swap) x u
  have H := SectionEmbedding.restrict_budget U r (FiveSectionData.axes 43) axes (retained swap) hr y hy hc'
  let t := A*B/u
  let z : Fin 6 → ℝ := ![t,A,x 2/u,x 3/u,x 4/u,x 5/u]
  have hZ : 1+t = 1/u := by
    dsimp only [t]
    field_simp [hu'.ne']
    dsimp only [u]
    ring
  have hA : 0 < A := hx _
  have hB : 0 < B := hx _
  have hdr : (chart swap).denominator.value z = A/u := by
    change (coordinate 1 : Expr 6).value z*((constant 1 : Expr 6).value z+(coordinate 0 : Expr 6).value z) = _
    simp only [constant_value,coordinate_value,Int.cast_one]
    change A*(1+t) = _
    simp only [hZ,div_eq_mul_inv,one_mul]
  have htail (i : Fin 6) (hi : 2 ≤ i.val) : y i = x i/u := by
    have ne : i ≠ removed swap := by
      have hlt : (removed swap).val < 2 := by cases swap <;> decide
      rintro rfl
      omega
    simp only [y,SixChamberProjection.projected,if_neg ne,if_pos (ha.2 i hi)]
  have hyA : y (pivot swap) = A := by
    have hsmall : ¬ 3 ≤ (axes (pivot swap)).val := by rcases ha.1 with ⟨h,_⟩ | ⟨h,_⟩ <;> rw [h] <;> decide
    simp only [y,SixChamberProjection.projected,if_neg hp,if_neg hsmall,A]
  refine ⟨z,?_,hA,⟨hdr ▸ div_pos hA hu',?_⟩,?_⟩
  · intro i
    fin_cases i
    · exact (div_pos (mul_pos hA hB) hu').le
    · exact hA.le
    all_goals exact (div_pos (hx _) hu').le
  · intro i
    rw [hdr]
    have hmain : (Expr.mul a (chart swap).denominator).value z = A/u * A := by
      change (coordinate 1 : Expr 6).value z*(chart swap).denominator.value z = _
      rw [coordinate_value,hdr]
      change A*(A/u) = _
      ring
    have hT : T.value z = A/u * B := by
      rw [T,coordinate_value]
      change A*B/u = _
      ring
    have commute (w : ℝ) : A*(w/u) = A/u*w := by ring
    fin_cases i
    · cases swap
      · exact hmain
      · exact hT
    · cases swap
      · exact hT
      · exact hmain
    all_goals
      change (coordinate 1 : Expr 6).value z*(coordinate _ : Expr 6).value z = _
      simp only [coordinate_value]
      exact commute _
  · have he : z ∘ tail = y ∘ retained swap := by
      funext i
      fin_cases i
      · exact hyA.symm
      all_goals exact (htail _ (by decide)).symm
    rw [he]
    exact H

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

def check (d L H M : ℕ) (swap : Bool) (p : List (Term 6)) (head : List (Term 5)) (rest : List (List (Term 5))) : Bool :=
  ProjectiveSection.checkExpression d L (chart swap) 1 p (total L H M head rest)

theorem positive (d L H M : ℕ) (swap : Bool) (p : List (Term 6)) (head : List (Term 5)) (rest : List (List (Term 5)))
    (h : check d L H M swap p head rest = true) (x z : Fin 6 → ℝ) (hz : ∀ i, 0 ≤ z i) (ha : 0 < z 1)
    (rep : Represents (chart swap) x z) (hh : 0 < value (z ∘ tail) head)
    (hr : ∀ q ∈ rest, 0 ≤ value (z ∘ tail) q) : 0 < value x p := by
  have he := ProjectiveSection.expression_identity d L (chart swap) 1 _ _ h x z rep
  have hZ : 0 < Z.value z := by
    simp only [Z,T,Expr.value,constant_value,coordinate_value,Int.cast_one]
    exact add_pos_of_pos_of_nonneg zero_lt_one (hz 0)
  have H : 0 < (total L H M head rest).value z := by
    simp only [total,Expr.value,power_value,a,coordinate_value]
    apply mul_pos (mul_pos (pow_pos ha _) (pow_pos hZ _))
    change 0 < value z (SectionEmbedding.liftTable tail head)+T.value z*(expression rest).value z
    rw [SectionEmbedding.value_lift tail tail.injective,T,coordinate_value]
    exact add_pos_of_pos_of_nonneg hh (mul_nonneg (hz 0) (expression_nonneg rest z (hz 0) hr))
  simp only [Nat.cast_one,one_mul] at he
  exact (mul_pos_iff_of_pos_left (pow_pos rep.1 L)).mp (he ▸ H)

end OMA.MDO4.DisjointProjection
