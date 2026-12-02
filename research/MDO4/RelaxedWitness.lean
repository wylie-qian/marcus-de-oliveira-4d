import MDO4.Certificate
import MDO4.PairCoherence
import MDO4.Isoclinic

/-! An exact witness against the joint block-positivity and squared-term
relaxation. The singleton law is realized by an orthogonal matrix. A
two-by-two block prevents any unitary from realizing the full block law. -/

namespace OMA.MDO4.RelaxedWitness

open scoped BigOperators Matrix
open DenseNodes (coordinateFunctional liftedVertex)

abbrev Perm := Equiv.Perm (Fin 4)

def numerator (σ : Perm) : ℤ :=
  match _root_.MDO4.Certificate.code σ with
  | 1243 | 2134 => 37
  | 1324 | 4231 => -7
  | 1342 | 2431 | 3124 | 4213 => 58
  | 1423 | 2314 | 3241 | 4132 => -25
  | 1432 | 3214 => -3
  | 2143 => 6643
  | 2341 | 4123 => 982
  | 2413 | 3142 => 468
  | 3412 => 7
  | 3421 | 4312 => 69
  | 4321 => 126
  | _ => 0

def blockNum (I J : Finset (Fin 4)) : ℤ :=
  ∑ σ : Perm, if I.image σ = J then numerator σ else 0

def table : Fin 4 → Fin 4 → ℤ :=
  ![![60, 8163, 574, 1203], ![8163, 60, 1203, 574],
    ![574, 1203, 60, 8163], ![1203, 574, 8163, 60]]

set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

theorem singleton_num : ∀ i a : Fin 4, blockNum {i} {a} = table i a := by decide

private theorem positive_num :
    ∀ I J : Finset (Fin 4), I.card = J.card → 0 < blockNum I J := by decide

private theorem atom_num : ∀ σ : Perm,
    (numerator σ)^2 * 10000^2 < ∏ i : Fin 4, table i (σ i) := by decide

private theorem total_num : ∑ σ : Perm, numerator σ = 10000 := by decide

noncomputable def weight (σ : Perm) : ℝ := (numerator σ : ℝ) / 10000

theorem block_eq (I J : Finset (Fin 4)) :
    blockMass weight I J = (blockNum I J : ℝ) / 10000 := by
  simp [blockMass, blockNum, weight, Finset.sum_div, ite_div]

theorem total_weight : ∑ σ : Perm, weight σ = 1 := by
  simp only [weight, ← Finset.sum_div, ← Int.cast_sum, total_num]
  norm_num

theorem blocks_positive (I J : Finset (Fin 4)) (h : I.card = J.card) :
    0 < blockMass weight I J := by
  rw [block_eq]
  exact div_pos (by exact_mod_cast positive_num I J h) (by norm_num)

theorem atoms_strict (σ : Perm) :
    (weight σ)^2 < ∏ i : Fin 4, blockMass weight {i} {σ i} := by
  simp only [block_eq, singleton_num, weight, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  have h : (numerator σ : ℝ)^2 * 10000^2 < ∏ i : Fin 4, (table i (σ i) : ℝ) := by
    exact_mod_cast atom_num σ
  rw [div_pow]
  apply (div_lt_div_iff₀ (by norm_num) (by norm_num)).mpr
  linarith only [h]

/-- All sixteen singleton masses are actually the squares of one orthogonal matrix. -/
theorem orthogonal_singletons : ∃ O : Matrix.orthogonalGroup (Fin 4) ℝ,
    ∀ i a, blockMass weight {i} {a} = (O.val i a)^2 := by
  let b : Fin 4 → ℝ := ![60/10000, 8163/10000, 574/10000, 1203/10000]
  let q : Fin 4 → ℝ := fun i => Real.sqrt (b i)
  have hb (i : Fin 4) : 0 ≤ b i := by fin_cases i <;> norm_num [b]
  have hq (i : Fin 4) : q i ^ 2 = b i := Real.sq_sqrt (hb i)
  have hunit : ∑ i, q i ^ 2 = 1 := by simp only [hq]; norm_num [Fin.sum_univ_succ, b]
  refine ⟨Isoclinic.leftOrthogonal q hunit, fun i a => ?_⟩
  rw [block_eq, singleton_num]
  change (table i a : ℝ) / 10000 = (Isoclinic.left q i a)^2
  fin_cases i <;> fin_cases a <;> norm_num [table, Isoclinic.left, hq, b] <;> rfl

private theorem pair_num : blockNum ({1, 3} : Finset (Fin 4)) {1, 3} = 1 := by decide

/-- The (2,4) by (2,4) minor violates the phase constraint forced by its four entries. -/
theorem no_unitary_block_law : ¬ ∃ U : unitary (Matrix (Fin 4) (Fin 4) ℂ),
    ∀ I J : Finset (Fin 4), blockMass (OMA.MDO4.weight U) I J = blockMass weight I J := by
  rintro ⟨U, hU⟩
  have hB (i a : Fin 4) : rowMarginal U i a = (table i a : ℝ)/10000 := by
    have h := (hU {i} {a}).trans (block_eq {i} {a})
    simpa [blockMass, rowMarginal, singleton_num] using h
  have hQ := (hU {1, 3} {1, 3}).trans (block_eq {1, 3} {1, 3})
  rw [pair_num] at hQ
  simp only [blockMass, Finset.image_insert, Finset.image_singleton] at hQ
  have h := pair_interference_bound U 1 3 1 3 (by decide) (by decide)
  dsimp only at h
  rw [hQ] at h
  simp only [hB] at h
  rw [show table 1 1 = 60 by decide, show table 3 3 = 60 by decide,
    show table 1 3 = 574 by decide, show table 3 1 = 574 by decide] at h
  norm_num at h

def nodeNumerators : Fin 4 → ℤ × ℤ := ![(49, 48), (20, 0), (-27, -12), (-8, 3)]

noncomputable def nodeSmall (a : Fin 4) : ℂ :=
  ⟨((nodeNumerators a).1 : ℝ) / 59, ((nodeNumerators a).2 : ℝ) / 59⟩

noncomputable def functionalSmall : (ℂ × ℂ) →ₗ[ℝ] ℝ :=
  coordinateFunctional ![24905, -77352, -321265, 361130]

def point (σ : Perm) : (ℤ × ℤ) × (ℤ × ℤ) :=
  let b := nodeNumerators (σ 1)
  let p := _root_.MDO4.Certificate.multiply (nodeNumerators (σ 0)) (59 + b.1, b.2)
  ((59 * p.1, 59 * p.2), _root_.MDO4.Certificate.multiply p (nodeNumerators (σ 2)))

def height (σ : Perm) : ℤ :=
  let x := point σ
  24905 * x.1.1 - 77352 * x.1.2 - 321265 * x.2.1 + 361130 * x.2.2

noncomputable abbrev vertex (σ : Perm) := liftedVertex 0 1 2 nodeSmall σ

private theorem eval_scaled (a : Fin 4 → ℝ) (σ : Perm) :
    coordinateFunctional a (vertex σ) =
      (a 0 * (point σ).1.1 + a 1 * (point σ).1.2 +
       a 2 * (point σ).2.1 + a 3 * (point σ).2.2) / 205379 := by
  simp [DenseNodes.coordinate_apply, vertex, liftedVertex, nodeSmall, point,
    _root_.MDO4.Certificate.multiply, Complex.mul_re, Complex.mul_im]
  ring

theorem score_eq_height (σ : Perm) : functionalSmall (vertex σ) = (height σ : ℝ)/205379 := by
  rw [functionalSmall, eval_scaled]
  simp [height]
  ring

def contact : Perm := ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩
def contactB : Perm := ⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by decide⟩
def contactC : Perm := ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩
def contactD : Perm := ⟨![3, 0, 1, 2], ![1, 2, 3, 0], by decide, by decide⟩
def negative : Perm := ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩

private theorem contact_point : point contact = ((127440, 56640), (-20160, -1200)) := by decide
private theorem contactB_point : point contactB = ((37760, -14160), (-4400, 3840)) := by decide
private theorem contactC_point : point contactC = ((60180, 3540), (47100, 51900)) := by decide
private theorem contactD_point : point contactD = ((-59472, -3540), (-20160, -1200)) := by decide

theorem maximum_height : height contact = 4836022320 ∧ ∀ σ : Perm, height σ ≤ height contact := by
  decide

theorem weighted_height_num : ∑ σ : Perm, numerator σ * height σ = 48395996866936 := by decide

theorem sees_Q : ∃ z : ℂ, functionalSmall (0, z) ≠ 0 := by
  use 1
  norm_num [functionalSmall, DenseNodes.coordinate_apply]
  change ¬ (-321265 : ℝ) = 0
  norm_num

theorem score_supports (σ : Perm) : functionalSmall (vertex σ) ≤ functionalSmall (vertex contact) := by
  rw [score_eq_height, score_eq_height]
  exact div_le_div_of_nonneg_right (by exact_mod_cast maximum_height.2 σ) (by norm_num)

theorem negative_below :
    weight negative < 0 ∧ functionalSmall (vertex negative) < functionalSmall (vertex contact) := by
  rw [weight, score_eq_height, score_eq_height, maximum_height.1,
    show numerator negative = -7 by decide, show height negative = -8104887584 by decide]
  norm_num

theorem mean_exceeds : functionalSmall (vertex contact) <
    ∑ σ : Perm, weight σ * functionalSmall (vertex σ) := by
  simp only [score_eq_height, maximum_height.1, weight, div_mul_div_comm, ← Int.cast_mul,
    ← Finset.sum_div, ← Int.cast_sum, weighted_height_num]
  norm_num

/-- The H2 relative-facet hypothesis, including its quantifier over every real functional. -/
theorem relative_facet (g : (ℂ × ℂ) →ₗ[ℝ] ℝ) (hg : ∀ σ : Perm,
    functionalSmall (vertex σ) = functionalSmall (vertex contact) → g (vertex σ) = g (vertex contact)) :
    ∃ r : ℝ, ∀ σ : Perm, g (vertex σ) - g (vertex contact) =
      r * (functionalSmall (vertex σ) - functionalSmall (vertex contact)) := by
  have hev (σ : Perm) : g (vertex σ) =
      (g (1, 0) * (point σ).1.1 + g (Complex.I, 0) * (point σ).1.2 +
       g (0, 1) * (point σ).2.1 + g (0, Complex.I) * (point σ).2.2) / 205379 := by
    rw [← DenseNodes.coordinate_evals g (vertex σ), eval_scaled]
    rfl
  have eqv (t : Perm) (h : height t = height contact) := hg t (by simp only [score_eq_height, h])
  have hB := eqv contactB (by decide)
  have hC := eqv contactC (by decide)
  have hD := eqv contactD (by decide)
  rw [hev, hev, contact_point, contactB_point] at hB
  rw [hev, hev, contact_point, contactC_point] at hC
  rw [hev, hev, contact_point, contactD_point] at hD
  norm_num at hB hC hD
  let r := g (0, Complex.I) / 361130
  have h0 : g (1, 0) = 24905 * r := by dsimp [r]; linarith only [hB, hC, hD]
  have h1 : g (Complex.I, 0) = -77352 * r := by dsimp [r]; linarith only [hB, hC, hD]
  have h2 : g (0, 1) = -321265 * r := by dsimp [r]; linarith only [hB, hC, hD]
  have heq (z : ℂ × ℂ) : g z = r * functionalSmall z := by
    rw [← DenseNodes.coordinate_evals g z]
    simp [DenseNodes.coordinate_apply, functionalSmall, h0, h1, h2, r]
    ring
  exact ⟨r, fun σ => by rw [heq (vertex σ), heq (vertex contact)]; ring⟩

end OMA.MDO4.RelaxedWitness
