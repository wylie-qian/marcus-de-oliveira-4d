import MDO4.RelaxedWitness
import MDO4.RelaxedOrdersData

/-! One abstract signed weight array violates the original facet bound for
every retained row order. The spectra and supporting functionals are checked
over the integers before interpreting them in the real lift. -/

namespace OMA.MDO4.RelaxedOrders

open scoped BigOperators Matrix
open DenseNodes (coordinateFunctional liftedVertex)

private def point (d : Datum) (o σ : Perm) : Fin 4 → ℤ :=
  let b := d.nodes (σ (o 1))
  let p := _root_.MDO4.Certificate.multiply (d.nodes (σ (o 0))) (d.denominator + b.1, b.2)
  let q := _root_.MDO4.Certificate.multiply p (d.nodes (σ (o 2)))
  ![d.denominator * p.1, d.denominator * p.2, q.1, q.2]

private def height (d : Datum) (o σ : Perm) : ℤ :=
  ∑ j, d.normal j * point d o σ j

private def rowDifference (d : Datum) (o : Perm) (i : Fin 3) (j : Fin 4) : ℤ :=
  point d o (d.contacts i.succ) j - point d o (d.contacts 0) j

private def minor (d : Datum) (o : Perm) : Matrix (Fin 3) (Fin 3) ℤ :=
  fun i j => rowDifference d o i j.castSucc

private def Valid (numerator : Perm → ℤ) (o : Perm) (d : Datum) : Prop :=
  0 < d.denominator ∧
  (∀ i j, d.nodes i = d.nodes j → i = j) ∧
  d.normal 3 ≠ 0 ∧ (minor d o).det ≠ 0 ∧
  (∀ i, height d o (d.contacts i) = height d o (d.contacts 0)) ∧
  (∀ σ, height d o σ ≤ height d o (d.contacts 0)) ∧
  numerator d.negative < 0 ∧ height d o d.negative < height d o (d.contacts 0) ∧
  10000 * height d o (d.contacts 0) < ∑ σ, numerator σ * height d o σ

private instance (numerator : Perm → ℤ) (o : Perm) (d : Datum) :
    Decidable (Valid numerator o d) := by
  unfold Valid
  infer_instance

private noncomputable def nodes (d : Datum) (j : Fin 4) : ℂ :=
  ⟨((d.nodes j).1 : ℝ) / (d.denominator : ℝ), ((d.nodes j).2 : ℝ) / (d.denominator : ℝ)⟩

private noncomputable def functional (d : Datum) : (ℂ × ℂ) →ₗ[ℝ] ℝ :=
  coordinateFunctional (fun j => (d.normal j : ℝ))

private noncomputable abbrev vertex (d : Datum) (o σ : Perm) : ℂ × ℂ :=
  liftedVertex (o 0) (o 1) (o 2) (nodes d) σ

private theorem eval_scaled (d : Datum) (o σ : Perm) (a : Fin 4 → ℝ)
    (hd : (d.denominator : ℝ) ≠ 0) :
    coordinateFunctional a (vertex d o σ) =
      (∑ j, a j * (point d o σ j : ℝ)) / (d.denominator : ℝ)^3 := by
  simp [DenseNodes.coordinate_apply, liftedVertex, nodes, point,
    _root_.MDO4.Certificate.multiply, Complex.mul_re, Complex.mul_im, Fin.sum_univ_succ]
  field_simp [hd]
  ring

private theorem eval_height (d : Datum) (o σ : Perm) (hd : (d.denominator : ℝ) ≠ 0) :
    functional d (vertex d o σ) = (height d o σ : ℝ) / (d.denominator : ℝ)^3 := by
  rw [functional, eval_scaled d o σ _ hd]
  simp [height]

private theorem equal_at_contact (d : Datum) (o : Perm) (hd : (d.denominator : ℝ) ≠ 0)
    (i : Fin 3) (a : Fin 4 → ℝ)
    (ha : coordinateFunctional a (vertex d o (d.contacts i.succ)) =
      coordinateFunctional a (vertex d o (d.contacts 0))) :
    ∑ j, (rowDifference d o i j : ℝ) * a j = 0 := by
  rw [eval_scaled d o _ a hd, eval_scaled d o _ a hd] at ha
  have he := (div_left_inj' (pow_ne_zero 3 hd)).mp ha
  simpa only [rowDifference, Int.cast_sub, sub_mul, mul_sub, Finset.sum_sub_distrib, mul_comm] using
    sub_eq_zero.mpr he

private theorem relative_facet (d : Datum) (o : Perm) (hd : (d.denominator : ℝ) ≠ 0)
    (hn : d.normal 3 ≠ 0) (hm : (minor d o).det ≠ 0)
    (hc : ∀ i, height d o (d.contacts i) = height d o (d.contacts 0))
    (g : (ℂ × ℂ) →ₗ[ℝ] ℝ) (hg : ∀ σ : Perm,
      functional d (vertex d o σ) = functional d (vertex d o (d.contacts 0)) →
      g (vertex d o σ) = g (vertex d o (d.contacts 0))) :
    ∃ r : ℝ, ∀ σ : Perm, g (vertex d o σ) - g (vertex d o (d.contacts 0)) =
      r * (functional d (vertex d o σ) - functional d (vertex d o (d.contacts 0))) := by
  let a : Fin 4 → ℝ := ![g (1, 0), g (Complex.I, 0), g (0, 1), g (0, Complex.I)]
  let b : Fin 4 → ℝ := fun j => (d.normal j : ℝ)
  let t := a 3 / b 3
  let w : Fin 4 → ℝ := fun j => a j - t * b j
  have hb3 : b 3 ≠ 0 := by
    change (d.normal 3 : ℝ) ≠ 0
    exact_mod_cast hn
  have hw3 : w 3 = 0 := by
    change a 3 - (a 3 / b 3) * b 3 = 0
    rw [div_mul_cancel₀ _ hb3, sub_self]
  have ga (z : ℂ × ℂ) : coordinateFunctional a z = g z := DenseNodes.coordinate_evals g z
  have hface (i : Fin 3) : functional d (vertex d o (d.contacts i.succ)) =
      functional d (vertex d o (d.contacts 0)) := by
    rw [eval_height d o _ hd, eval_height d o _ hd, hc i.succ]
  have hrow (i : Fin 3) : ∑ j, (rowDifference d o i j : ℝ) * w j = 0 := by
    have ha := equal_at_contact d o hd i a (by simpa only [ga] using hg _ (hface i))
    have hb := equal_at_contact d o hd i b (hface i)
    calc
      ∑ j, (rowDifference d o i j : ℝ) * w j =
          (∑ j, (rowDifference d o i j : ℝ) * a j) -
            t * (∑ j, (rowDifference d o i j : ℝ) * b j) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        unfold w
        ring
      _ = 0 := by rw [ha, hb, mul_zero, sub_zero]
  let M := (Int.castRingHom ℝ).mapMatrix (minor d o)
  have hMd : M.det ≠ 0 := by
    dsimp only [M]
    rw [← RingHom.map_det]
    change ((minor d o).det : ℝ) ≠ 0
    exact_mod_cast hm
  let u : Fin 3 → ℝ := fun j => w j.castSucc
  have hker : M *ᵥ u = M *ᵥ 0 := by
    ext i
    rw [Matrix.mulVec_zero]
    change (∑ j : Fin 3, (rowDifference d o i j.castSucc : ℝ) * w j.castSucc) = 0
    simpa only [Fin.sum_univ_castSucc, show Fin.last 3 = (3 : Fin 4) from rfl,
      hw3, mul_zero, add_zero] using hrow i
  have hu : u = 0 := Matrix.mulVec_injective_of_det_ne_zero hMd hker
  have he (j : Fin 4) : a j = t * b j := by
    apply sub_eq_zero.mp
    exact Fin.lastCases hw3 (fun z => congrFun hu z) j
  have hgf (z : ℂ × ℂ) : g z = t * functional d z := by
    rw [← ga z]
    simp only [functional, DenseNodes.coordinate_apply, he]
    ring
  exact ⟨t, fun σ => by rw [hgf, hgf]; ring⟩

/-- The H2 hypotheses and strict reverse inequality for the given row order and weights. -/
def Counterexample (w : Perm → ℝ) (o : Perm) : Prop :=
  ∃ (c : Fin 4 → ℂ) (f : (ℂ × ℂ) →ₗ[ℝ] ℝ) (s : Perm),
    let V := liftedVertex (o 0) (o 1) (o 2) c
    Function.Injective c ∧
    (∃ q : ℂ, f (0, q) ≠ 0) ∧
    (∀ σ : Perm, f (V σ) ≤ f (V s)) ∧
    (∀ g : (ℂ × ℂ) →ₗ[ℝ] ℝ,
      (∀ σ : Perm, f (V σ) = f (V s) → g (V σ) = g (V s)) →
      ∃ r : ℝ, ∀ σ : Perm, g (V σ) - g (V s) = r * (f (V σ) - f (V s))) ∧
    (∃ σ : Perm, w σ < 0 ∧ f (V σ) < f (V s)) ∧
    f (V s) < ∑ σ : Perm, w σ * f (V σ)

private theorem of_valid (numerator : Perm → ℤ) (o : Perm) (d : Datum)
    (h : Valid numerator o d) : Counterexample (fun σ => (numerator σ : ℝ) / 10000) o := by
  obtain ⟨hpos, hinj, hn, hm, hc, hmax, hneg, hbelow, hex⟩ := h
  have hdpos : 0 < (d.denominator : ℝ) := by exact_mod_cast hpos
  have hd := ne_of_gt hdpos
  have hn3 : (d.normal 3 : ℝ) ≠ 0 := by exact_mod_cast hn
  refine ⟨nodes d, functional d, d.contacts 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j he
    apply hinj i j
    apply Prod.ext
    · have hr := congrArg Complex.re he
      exact_mod_cast (div_left_inj' hd).mp hr
    · have hi := congrArg Complex.im he
      exact_mod_cast (div_left_inj' hd).mp hi
  · refine ⟨Complex.I, ?_⟩
    simpa [functional, DenseNodes.coordinate_apply] using hn3
  · intro σ
    rw [eval_height d o σ hd, eval_height d o _ hd]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hmax σ) (by positivity)
  · exact relative_facet d o hd hn hm hc
  · refine ⟨d.negative, div_neg_of_neg_of_pos (by exact_mod_cast hneg) (by norm_num), ?_⟩
    rw [eval_height d o _ hd, eval_height d o _ hd]
    exact div_lt_div_of_pos_right (by exact_mod_cast hbelow) (by positivity)
  · simp only [eval_height d o _ hd, div_mul_div_comm, ← Int.cast_mul,
      ← Finset.sum_div, ← Int.cast_sum]
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    have hR : (10000 : ℝ) * (height d o (d.contacts 0) : ℝ) <
        ((∑ σ : Perm, numerator σ * height d o σ : ℤ) : ℝ) := by exact_mod_cast hex
    nlinarith only [mul_lt_mul_of_pos_right hR (pow_pos hdpos 3)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private theorem permutation_surjective : ∀ o : Perm, ∃ i, permutation i = o := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem valid_data (i : Fin 24) :
    Valid RelaxedWitness.numerator (permutation i) (data i) := by
  fin_cases i <;> decide

/-- The same signed weights violate a nonvertical relative facet in every row order. -/
theorem all_row_orders (o : Perm) : Counterexample RelaxedWitness.weight o := by
  obtain ⟨i, rfl⟩ := permutation_surjective o
  exact of_valid _ _ _ (valid_data i)

/-- Every deletion and ordering of the three retained rows admits a violation. -/
theorem all_erased_rows (k i j l : Fin 4) (hrows : Finset.univ.erase k = {i, j, l})
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    ∃ o : Perm, o 0 = i ∧ o 1 = j ∧ o 2 = l ∧ o 3 = k ∧ Counterexample RelaxedWitness.weight o := by
  have hik : i ≠ k := Finset.ne_of_mem_erase (by rw [hrows]; simp)
  have hjk : j ≠ k := Finset.ne_of_mem_erase (by rw [hrows]; simp)
  have hlk : l ≠ k := Finset.ne_of_mem_erase (by rw [hrows]; simp)
  let a : Fin 4 → Fin 4 := ![i, j, l, k]
  have ha : Function.Injective a := by
    intro m n h
    fin_cases m <;> fin_cases n <;> simp_all [a, eq_comm]
  let o := Equiv.ofBijective a ⟨ha, Finite.surjective_of_injective ha⟩
  exact ⟨o, rfl, rfl, rfl, rfl, all_row_orders o⟩

/-- Strictly positive blocks and strict atom bounds allow a failure in all 24 row orders. -/
theorem counterexample_to_joint_relaxation :
    ∃ w : Perm → ℝ, (∑ σ, w σ) = 1 ∧
      (∀ I J : Finset (Fin 4), I.card = J.card → 0 < blockMass w I J) ∧
      (∀ σ : Perm, (w σ)^2 < ∏ i : Fin 4, blockMass w {i} {σ i}) ∧
      ∀ o : Perm, Counterexample w o :=
  ⟨RelaxedWitness.weight, RelaxedWitness.total_weight, RelaxedWitness.blocks_positive,
    RelaxedWitness.atoms_strict, all_row_orders⟩

end OMA.MDO4.RelaxedOrders
