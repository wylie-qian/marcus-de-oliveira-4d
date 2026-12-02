import MDO4.SixRow96TailParameters

/-! Endpoint inertia on the connected cone of nondegenerate singleton triangles. -/
namespace OMA.MDO4.SixRow96Tail

open scoped BigOperators Matrix Polynomial Topology
open Set Matrix Polynomial QuadraticForm
open SixRow96Radial (axes terms moving radial chi crossedMass coeff_five coeff_zero natDegree_le)
open SixRow96Spectrum (along continuous_along along_symm det_ne_zero)
open SixRow96Seed (reference)

set_option maxHeartbeats 800000
set_option maxRecDepth 9000
set_option Elab.async false

private abbrev Vec := Fin 6 → ℝ

/-- Compose the Hessian path with continuous singleton and radial coordinates. -/
theorem continuous_path {T : Type*} [TopologicalSpace T] (x : T → Vec) (t : T → ℝ)
    (hx : Continuous x) (ht : Continuous t) : Continuous (fun u => along (x u) (t u)) := by
  let pair : T → Vec × ℝ := fun u => (x u,t u)
  have hp : Continuous pair := hx.prodMk ht
  change Continuous ((fun p : Vec × ℝ => along p.1 p.2) ∘ pair)
  exact Continuous.comp (f := pair) (g := fun p : Vec × ℝ => along p.1 p.2) continuous_along hp

private theorem reference_far_index (t : ℝ) (ht : 14 ≤ t) :
    sigNeg (along (reference (R := ℝ)) t).toQuadraticForm' = 5 := by
  have hRefPos (i : Fin 6) : 0 < reference (R := ℝ) i := by
    have h := input_pos ref i
    rw [ref_input] at h
    exact h
  let B : ℝ → Matrix (Fin 14) (Fin 14) ℝ := fun u => along reference u
  have hB : Continuous B := continuous_path (fun _ => reference) id continuous_const continuous_id
  have hBS (u : ℝ) (_ : u ∈ Ici 14) : (B u).IsSymm := along_symm _ u
  have hBD (u : ℝ) (hu : u ∈ Ici 14) : (B u).det ≠ 0 :=
    det_ne_zero reference ((by norm_num : (0:ℝ)≤14).trans hu) (fun i => (hRefPos i).le) (SixRow96Seed.reference_tail hu).ne
  have h₀ : (14:ℝ) ∈ Ici 14 := mem_Ici.mpr le_rfl
  have h := SpectralInertia.sigNeg_eq_on_preconnected B hB (isPreconnected_Ici (a:=14)) hBS hBD ht h₀
  exact h.trans SixRow96Seed.reference_index

/-- A finite sample chosen continuously in the negative tail always has index five. -/
theorem far_index (x : Vec) (hx : ∀ i, 0 < x i) (hchi : chi x < 0) :
    sigNeg (along x (far x)).toQuadraticForm' = 5 := by
  obtain ⟨z,hz⟩ := exists_input x hx hchi
  let _ : PreconnectedSpace Parameters := isPreconnected_iff_preconnectedSpace.mp convex_domain.isPreconnected
  let A (u : Parameters) : Matrix (Fin 14) (Fin 14) ℝ := along (input u) (far (input u))
  have hA : Continuous A := continuous_path input (fun u => far (input u)) continuous_input continuous_far
  have hsym (u : Parameters) : (A u).IsSymm := along_symm _ _
  have hdet (u : Parameters) : (A u).det ≠ 0 := det_ne_zero _
    ((by norm_num : (0:ℝ)≤14).trans (far_lower _ (input_pos u) (input_chi u)))
    (fun i => (input_pos u i).le) (far_negative _ (input_pos u) (input_chi u)).ne
  have he := (SpectralInertia.sigNeg_locallyConstant A hA hsym hdet).apply_eq_of_preconnectedSpace z ref
  have hF : (14:ℝ) ≤ far reference := ref_input ▸ far_lower _ (input_pos ref) (input_chi ref)
  have href : sigNeg (A ref).toQuadraticForm' = 5 := by
    change sigNeg (along (input ref) (far (input ref))).toQuadraticForm' = 5
    exact ref_input.symm ▸ reference_far_index (far reference) hF
  have hZ : sigNeg (along (input z) (far (input z))).toQuadraticForm' = 5 := he.trans href
  exact hz ▸ hZ

theorem start_index (x : Vec) (hx : ∀ i, 0 ≤ x i) : sigNeg (along x 0).toQuadraticForm' = 7 := by
  let S : Set Vec := Set.pi Set.univ (fun _ => Ici (0:ℝ))
  let A (z : Vec) := along z 0
  have hA : Continuous A := continuous_path id (fun _ => 0) continuous_id continuous_const
  have hDet (z : Vec) (hz : z ∈ S) : (A z).det ≠ 0 := by
    have h₀ (i) : 0 ≤ z i := hz _ (mem_univ i)
    apply det_ne_zero z le_rfl h₀
    rw [← Polynomial.coeff_zero_eq_eval_zero,coeff_zero]
    have h0 := h₀ 0
    have h1 := h₀ 1
    have h2 := h₀ 2
    positivity
  have he := SpectralInertia.sigNeg_eq_on_preconnected A hA (s := S)
    (convex_pi (fun _ _ => convex_Ici _)).isPreconnected (fun z _ => along_symm z 0) hDet
    (show x ∈ S from fun i _ => hx i) (show (fun _ => (0:ℝ)) ∈ S from fun _ _ => mem_Ici.mpr le_rfl)
  exact he.trans SixRow96Seed.origin_index

end OMA.MDO4.SixRow96Tail
