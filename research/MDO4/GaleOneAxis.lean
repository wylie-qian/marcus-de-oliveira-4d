import MDO4.GaleEvaluationCorrect
import MDO4.GaleLocalHeight
import MDO4.GaleSectionCircuit
import MDO4.GaleWeightCheck

/-! Local spectral height exclusions on all thirteen one-axis sections. -/
namespace OMA.MDO4.GaleOneAxis

open scoped BigOperators Matrix
open BlockGapCoordinates (exceptional exceptionalInt ordinary ordinaryInt)
open GaleCanonicalBudget (normalizedScores)
open GaleMatchingCoordinates (extend)
open GalePackedHomogeneous (Expr Separates checkShifted eval_eq_of_shifted_check separates_of_check)
open GaleSectionCircuit (squaredMoment cubedMoment octic shifted)
open GaleSectionValue (cachedRows rowBase rowAxes)
open SpectralMatching (basisIndex)

private def row (a : Fin 13) (m : Fin 105) : Expr 3 1 :=
  let r := cachedRows[m.val]!
  rowBase r • .var 0 + (rowAxes r)[a.val]! • .var 1

private def point (x t : ℝ) : Fin 3 → ℝ := ![1,x,t]

private def score (a : Fin 13) (x : ℝ) (i : Fin 14) : ℝ :=
  exceptional (basisIndex i) + x*ordinary a (basisIndex i)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 30000000 in
private theorem base_match (m : Fin 105) :
    rowBase cachedRows[m.val]! = extend (fun i => exceptionalInt (basisIndex i)) m := by
  revert m
  decide +kernel

private theorem eval_row (j : Fin 13) (x t : ℝ) (m : Fin 105) :
    (row j m).eval (point x t) = extend (score j x) m := by
  simp only [row, Expr.eval_add, Expr.eval_scale, Expr.eval_var, point, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_one, base_match, GaleEvaluationCorrect.ordinary_matching,
    score, exceptional, ordinary, extend, Int.cast_sum, Int.cast_mul, Int.cast_id, mul_add, Finset.sum_mul,
    Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

private def power {n : ℕ} (u : Expr n 1) : (d : ℕ) → Expr n d
  | 0 => .constant 1
  | d+1 => (power u d).mul u

-- Homogenize a univariate polynomial from its increasing coefficient list.
private def line {n : ℕ} (u x : Expr n 1) : (d : ℕ) → List ℤ → Expr n d
  | 0, c => .constant (c.headD 0)
  | d+1, c => c.headD 0 • power u (d+1) + (line u x d c.tail).mul x

private abbrev homogeneous (d : ℕ) (c : List ℤ) : Expr 3 d := line (.var 0) (.var 1) d c
private abbrev height : Expr 3 1 := .var 2

private def kind : Fin 13 → Fin 5 := ![0,1,0,2,2,2,2,3,3,3,3,4,4]
private def residueData : Fin 5 → List ℤ := ![[1,1],[1,2,1],[1,3,3,1],[1,2,1],[1,3,3,1]]
private def zData : Fin 5 → Fin 3 → List ℤ := ![
  ![[24,12],[0,24],[24]],
  ![[24,24,12],[0,24,12],[24,24]],
  ![[24,36,12],[0,12],[24]],
  ![[24,48,36,12],[0,-24,-36,-12],[24,48,24]],
  ![[24,60,60,36,12],[0,-36,-84,-60,-12],[24,72,72,24]]]

private def residue (j : Fin 5) : Expr 3 10 := (-72 : ℤ) • homogeneous 10 (residueData j)

private def multiplier (j : Fin 5) : Expr 3 7 :=
  homogeneous 7 (zData j 0) + (homogeneous 6 (zData j 1)).mul height +
    ((homogeneous 5 (zData j 2)).mul height).mul height

private def lhs (j : Fin 13) : Expr 3 10 :=
  (3 : ℤ) • ((squaredMoment (row j)).mul (octic (shifted (row j) height))) + residue (kind j)

private def rhs (j : Fin 13) : Expr 3 10 :=
  ((3 : ℤ) • ((squaredMoment (row j)).mul height) - cubedMoment (row j)).mul (multiplier (kind j))

private def weights : Fin 3 → ℕ := ![0,1,11]

private theorem separated : Separates weights 10 := separates_of_check _ _ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checked (j : Fin 13) : checkShifted weights 64 (lhs j) (rhs j) = true := by
  fin_cases j <;> decide +kernel

private def exponent : Fin 5 → ℕ := ![1,2,3,2,3]

private theorem eval_residue (j : Fin 5) (x t : ℝ) :
    (residue j).eval (point x t) = -72*(1+x)^exponent j := by
  fin_cases j <;> norm_num [residue, residueData, homogeneous, line, power, point, exponent] <;> ring

private theorem eval_height (x t : ℝ) : height.eval (point x t) = t := rfl

private theorem identity (j : Fin 13) (x t : ℝ) :
    3*SpectralCubic.quadratic (score j x)*
      GaleIndexedQuartic.indexedQuartic (t • SpectralCubic.ones - score j x) +
      (-72*(1+x)^exponent (kind j)) =
    (3*SpectralCubic.quadratic (score j x)*t-SpectralCubic.cubic (score j x))*
      (multiplier (kind j)).eval (point x t) := by
  have hv := eval_row j x t
  have hs := GaleSectionCircuit.eval_shifted _ _ height _ hv
  rw [eval_height] at hs
  have eqn := eval_eq_of_shifted_check separated 64 _ _ (checked j) (point x t)
  simp only [lhs, rhs, Expr.eval_add, Expr.eval_sub, Expr.eval_scale, Expr.eval_mul,
    GaleSectionCircuit.eval_squaredMoment _ _ _ hv, GaleSectionCircuit.eval_cubedMoment _ _ _ hv,
    GaleSectionCircuit.eval_octic _ _ _ hs, eval_height, eval_residue, Int.cast_ofNat] at eqn
  simpa only [mul_assoc] using eqn

/-- Every nonnegative point on each physical axis excludes a rank-two
height, including the common zero-axis endpoint. -/
theorem height_obstruction (j : Fin 13) (x : ℝ) (hx : 0 ≤ x) :
    GaleLocalHeight.HeightObstruction
      (normalizedScores (fun a => if a = j then x else 0)) := by
  have hs : normalizedScores (fun a => if a = j then x else 0) = score j x := by
    funext i
    simp [normalizedScores, score, ite_mul]
  rw [hs]
  exact GaleLocalHeight.of_section_identity _ _ _ (by positivity) (identity j x)

/-- The corresponding local budget exclusion depends only on the cardinality
of the positive support; its positive coordinate may be any physical axis. -/
theorem of_card_le_one (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hs : (SevenContactTarget.positiveSupport x).card ≤ 1) :
    GaleLocalHeight.HeightObstruction (normalizedScores x) := by
  classical
  by_cases h : ∃ i, 0 < x i
  · obtain ⟨i,hi⟩ := h
    have sole (j : Fin 13) (hj : j ≠ i) : x j = 0 := by
      apply le_antisymm _ (hx j)
      apply le_of_not_gt
      intro hp
      apply hj
      apply Finset.card_le_one.mp hs
      · simpa [SevenContactTarget.positiveSupport] using hp
      · simpa [SevenContactTarget.positiveSupport] using hi
    have he : (fun a => if a = i then x i else 0) = x := by
      funext a
      by_cases ha : a = i <;> simp [ha, sole]
    simpa only [he] using height_obstruction i (x i) (hx i)
  · have he (i : Fin 13) : x i = 0 := le_antisymm (le_of_not_gt fun hi => h ⟨i,hi⟩) (hx i)
    have hz : x = fun _ => 0 := funext he
    simpa [hz] using height_obstruction 0 0 (le_refl 0)

end OMA.MDO4.GaleOneAxis
