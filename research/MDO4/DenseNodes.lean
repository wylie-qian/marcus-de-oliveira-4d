import MDO4.Weights
import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1

/-! For fixed retained rows, the full support inequality extends from Gaussian
rational nodes and rational functional coordinates to arbitrary complex nodes
and real-linear functionals. -/

namespace OMA.MDO4.DenseNodes

open scoped BigOperators

/-- Nodes with independently specified rational real and imaginary parts. -/
noncomputable def gaussianNodes {n : Type*} (q : n → ℚ × ℚ) : n → ℂ :=
  fun i => ⟨(q i).1, (q i).2⟩

private theorem gaussianNodes_denseRange {n : Type*} : DenseRange (@gaussianNodes n) := by
  have hrat : DenseRange (fun q : ℚ => (q : ℝ)) := Rat.denseRange_cast
  have hc : DenseRange (fun z : ℚ × ℚ => (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)) :=
    Complex.equivRealProdCLM.symm.surjective.denseRange.comp (hrat.prodMap hrat)
      Complex.equivRealProdCLM.symm.continuous
  exact DenseRange.piMap (fun _ : n => hc)

/-- The product and its third-row multiple from the H2 lift. -/
noncomputable def liftedVertex {n : Type*} (i j l : n) (c : n → ℂ)
    (σ : Equiv.Perm n) : ℂ × ℂ :=
  let P := c (σ i) * (1 + c (σ j))
  (P, P * c (σ l))

/-- Some lifted vertex has score at least the signed weighted score. -/
def HasSupport {n : Type*} [Fintype n] [DecidableEq n] (w : Equiv.Perm n → ℝ)
    (i j l : n) (c : n → ℂ) (f : (ℂ × ℂ) →ₗ[ℝ] ℝ) : Prop :=
  ∃ s : Equiv.Perm n, (∑ τ, w τ * f (liftedVertex i j l c τ)) ≤ f (liftedVertex i j l c s)

private theorem continuous_support_of_dense {A X ι : Type*} [TopologicalSpace X] [Fintype ι]
    (d : A → X) (hd : DenseRange d) (w : ι → ℝ) (score : ι → X → ℝ)
    (hc : ∀ τ, Continuous (score τ))
    (h : ∀ a, ∃ s, (∑ τ, w τ * score τ (d a)) ≤ score s (d a)) (x : X) :
    ∃ s, (∑ τ, w τ * score τ x) ≤ score s x := by
  let good := ⋃ s : ι, {y : X | (∑ τ, w τ * score τ y) ≤ score s y}
  have hclosed : IsClosed good := isClosed_iUnion_of_finite (fun s => isClosed_le
    (continuous_finsetSum _ (fun τ _ => continuous_const.mul (hc τ))) (hc s))
  have hsub : Set.range d ⊆ good := by
    rintro _ ⟨a, rfl⟩
    exact Set.mem_iUnion.mpr (h a)
  exact Set.mem_iUnion.mp (closure_minimal hsub hclosed (hd x))

/-- The rows and weights stay fixed when extending the support inequality in the nodes. -/
theorem support_of_gaussian_nodes {n : Type*} [Fintype n] [DecidableEq n]
    (w : Equiv.Perm n → ℝ) (i j l : n)
    (h : ∀ (q : n → ℚ × ℚ) (f : (ℂ × ℂ) →ₗ[ℝ] ℝ), HasSupport w i j l (gaussianNodes q) f)
    (c : n → ℂ) (f : (ℂ × ℂ) →ₗ[ℝ] ℝ) : HasSupport w i j l c f := by
  exact continuous_support_of_dense gaussianNodes gaussianNodes_denseRange w
    (fun s z => f (liftedVertex i j l z s))
    (fun _ => f.continuous_of_finiteDimensional.comp (by unfold liftedVertex; fun_prop))
    (fun q => h q f) c

/-- Any maximizing vertex is an upper bound once some vertex is an upper bound. -/
theorem support_bound_of_gaussian_nodes {n : Type*} [Fintype n] [DecidableEq n]
    (w : Equiv.Perm n → ℝ) (i j l : n)
    (h : ∀ (q : n → ℚ × ℚ) (f : (ℂ × ℂ) →ₗ[ℝ] ℝ), HasSupport w i j l (gaussianNodes q) f)
    (c : n → ℂ) (f : (ℂ × ℂ) →ₗ[ℝ] ℝ) (s : Equiv.Perm n)
    (hmax : ∀ τ, f (liftedVertex i j l c τ) ≤ f (liftedVertex i j l c s)) :
    (∑ τ, w τ * f (liftedVertex i j l c τ)) ≤ f (liftedVertex i j l c s) := by
  obtain ⟨t, ht⟩ := support_of_gaussian_nodes w i j l h c f
  exact ht.trans (hmax t)

/-- Full support for Gaussian rational nodes suffices for H2 with its fixed choice of rows. -/
theorem h2_of_gaussian_nodes
    (h : ∀ (n : Type) [Fintype n] [DecidableEq n], Fintype.card n = 4 →
      ∀ U : unitary (Matrix n n ℂ), ∃ k i j l : n,
        Finset.univ.erase k = {i, j, l} ∧ i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
        ∀ (q : n → ℚ × ℚ) (f : (ℂ × ℂ) →ₗ[ℝ] ℝ),
          HasSupport (weight U) i j l (gaussianNodes q) f) :
    OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1.H2 := by
  intro n _ _ hn U
  obtain ⟨k, i, j, l, hrows, hij, hil, hjl, hrational⟩ := h n hn U
  refine ⟨k, i, j, l, hrows, hij, hil, hjl, ?_⟩
  intro c f s w V _ hmax _ _
  exact support_bound_of_gaussian_nodes w i j l hrational c f s hmax

/-- The coordinates of a real-linear functional in the order `Re P, Im P, Re Q, Im Q`. -/
noncomputable def coordinateFunctional (a : Fin 4 → ℝ) : (ℂ × ℂ) →ₗ[ℝ] ℝ :=
  a 0 • (Complex.reLm.comp (LinearMap.fst ℝ ℂ ℂ)) +
  a 1 • (Complex.imLm.comp (LinearMap.fst ℝ ℂ ℂ)) +
  a 2 • (Complex.reLm.comp (LinearMap.snd ℝ ℂ ℂ)) +
  a 3 • (Complex.imLm.comp (LinearMap.snd ℝ ℂ ℂ))

private theorem coordinate_apply (a : Fin 4 → ℝ) (z : ℂ × ℂ) :
    coordinateFunctional a z = a 0 * z.1.re + a 1 * z.1.im + a 2 * z.2.re + a 3 * z.2.im := by
  simp [coordinateFunctional, smul_eq_mul]

private theorem coordinate_evals (f : (ℂ × ℂ) →ₗ[ℝ] ℝ) (z : ℂ × ℂ) :
    coordinateFunctional ![f (1, 0), f (Complex.I, 0), f (0, 1), f (0, Complex.I)] z = f z := by
  have hz : z = z.1.re • ((1 : ℂ), (0 : ℂ)) + z.1.im • (Complex.I, 0) +
      z.2.re • (0, 1) + z.2.im • (0, Complex.I) := by
    apply Prod.ext <;> apply Complex.ext <;> simp
  conv_rhs => rw [hz]
  simp only [map_add, map_smul, smul_eq_mul]
  simp [coordinate_apply, mul_comm]

/-- It suffices to check functionals whose four coordinates are rational. -/
theorem support_of_rational_functionals {n : Type*} [Fintype n] [DecidableEq n]
    (w : Equiv.Perm n → ℝ) (i j l : n) (c : n → ℂ)
    (h : ∀ a : Fin 4 → ℚ, HasSupport w i j l c (coordinateFunctional (fun k => a k)))
    (f : (ℂ × ℂ) →ₗ[ℝ] ℝ) : HasSupport w i j l c f := by
  let castCoords (a : Fin 4 → ℚ) (k : Fin 4) : ℝ := a k
  have hd : DenseRange castCoords := DenseRange.piMap (fun _ : Fin 4 => Rat.denseRange_cast)
  have hc (σ : Equiv.Perm n) :
      Continuous (fun a => coordinateFunctional a (liftedVertex i j l c σ)) := by
    simp only [coordinate_apply]
    fun_prop
  simpa only [HasSupport, coordinate_evals] using
    continuous_support_of_dense castCoords hd w
      (fun σ a => coordinateFunctional a (liftedVertex i j l c σ)) hc h
      ![f (1, 0), f (Complex.I, 0), f (0, 1), f (0, Complex.I)]

/-- Checking Gaussian rational nodes and rational functional coordinates suffices for H2. -/
theorem h2_of_rational_data
    (h : ∀ (n : Type) [Fintype n] [DecidableEq n], Fintype.card n = 4 →
      ∀ U : unitary (Matrix n n ℂ), ∃ k i j l : n,
        Finset.univ.erase k = {i, j, l} ∧ i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
        ∀ (q : n → ℚ × ℚ) (a : Fin 4 → ℚ),
          HasSupport (weight U) i j l (gaussianNodes q) (coordinateFunctional (fun k => a k))) :
    OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1.H2 := by
  apply h2_of_gaussian_nodes
  intro n _ _ hn U
  obtain ⟨k, i, j, l, hrows, hij, hil, hjl, hrational⟩ := h n hn U
  exact ⟨k, i, j, l, hrows, hij, hil, hjl, fun q f =>
    support_of_rational_functionals (weight U) i j l (gaussianNodes q) (hrational q) f⟩

end OMA.MDO4.DenseNodes
