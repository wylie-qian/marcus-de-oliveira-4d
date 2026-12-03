import MDO4.ContactRectangleRows

/-! Classify rectangles whose four affine gap functions agree throughout a six-axis section. -/
namespace OMA.MDO4.FlatMatchingRectangles

open BlockGapCoordinates (exceptionalInt ordinaryInt)
open RelaxedOrders (permutation)
open scoped BigOperators

private def columns : Fin 6 → Finset (Fin 4) :=
  ![{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}]

/-- The first pair of rows is the pair containing zero. Choose its other row and its two columns. -/
def corners : Fin 3 → Fin 6 → Fin 4 → Fin 24 := ![
  ![![0,1,6,7],![2,3,12,13],![4,5,18,19],![8,9,14,15],![10,11,20,21],![16,17,22,23]],
  ![![2,4,8,10],![0,5,14,16],![1,3,20,22],![6,11,12,17],![7,9,18,23],![13,15,19,21]],
  ![![3,5,9,11],![1,4,15,17],![0,2,21,23],![7,10,13,16],![6,8,19,22],![12,14,18,20]]]

theorem columns_complete : ∀ T : Finset (Fin 4), T.card = 2 → ∃ c, columns c = T := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem corners_spec : ∀ b c, Finset.univ.image (corners b c) =
    Finset.univ.filter (fun p : Fin 24 => ({permutation p 0, permutation p b.succ} : Finset _) = columns c) := by
  decide +kernel

abbrev Flat {α : Type*} (b : Fin 3) (c : Fin 6) (v : Fin 24 → α) : Prop :=
  ∀ k, v (corners b c k) = v (corners b c 0)

private abbrev profiles (j : Fin 103) (b : Fin 3) (c : Fin 6) :=
  Flat b c exceptionalInt ∧ ∀ i : Fin 6, Flat b c (ordinaryInt (SixSectionData.axes j i))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 36000000 in
private theorem profile_rows : ∀ j : Fin 103,
    (∃ b c, profiles j b c) ↔ j ∈ ContactRectangleRows.cases := by decide +kernel

/-- The normalized affine gap on all 24 permutations. A common real height gives the same equalities. -/
noncomputable def gap (j : Fin 103) (x : Fin 6 → ℝ) (p : Fin 24) : ℝ :=
  (exceptionalInt p : ℝ) + ∑ i, x i * (ordinaryInt (SixSectionData.axes j i) p : ℝ)

private theorem flat_iff (j : Fin 103) (b : Fin 3) (c : Fin 6) :
    (∀ x : Fin 6 → ℝ, (∀ i, 0 ≤ x i) → Flat b c (gap j x)) ↔ profiles j b c := by
  constructor
  · intro h
    have hzero : Flat b c exceptionalInt := by
      intro k
      have he := h 0 (fun _ => le_rfl) k
      simp only [gap, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at he
      exact_mod_cast he
    refine ⟨hzero, ?_⟩
    intro i k
    have he := h (fun t => if t = i then 1 else 0) (fun _ => by split <;> norm_num) k
    simp [gap, ite_mul] at he
    have hbase : (exceptionalInt (corners b c k) : ℝ) = exceptionalInt (corners b c 0) := by
      exact_mod_cast hzero k
    rw [hbase] at he
    exact_mod_cast add_left_cancel he
  · rintro ⟨h0,hi⟩ x _ k
    unfold gap
    rw [h0 k]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => by rw [hi i k])

/-- Among all rectangle choices and all 103 sections, exactly the fifteen previously used rows
have four gap functions that agree for every nonnegative choice of the six coefficients. -/
theorem row_iff (j : Fin 103) :
    (∃ b c, ∀ x : Fin 6 → ℝ, (∀ i, 0 ≤ x i) → Flat b c (gap j x)) ↔ j ∈ ContactRectangleRows.cases := by
  rw [← profile_rows]
  exact exists_congr fun b => exists_congr fun c => flat_iff j b c

end OMA.MDO4.FlatMatchingRectangles
