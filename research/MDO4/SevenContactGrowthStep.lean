import MDO4.CurveContactGrowth
import MDO4.SpectralContact

/-! Growth from an arbitrary strict violation to seven maximizers in the original
lifted coordinates, with the same unitary and reference permutation. -/
namespace OMA.MDO4.SevenContactGrowthStep

open scoped BigOperators Matrix
open MvPolynomial ContactGrowth
open ProductCone (Perm)
open SpectralOrbit (Unitary4)

private theorem excess_value (U : Unitary4) (p : Perm) (x : Params) :
    (aeval x (excess U p)).re = (∑ s, weight U s * (aeval x (matching s)).re) -
      (aeval x (matching p)).re := by
  have hm : (∑ s, weight U s) = 1 :=
    R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.signed_mass_one U
  rw [eval_excess]
  simp only [centered, map_sub, Complex.sub_re, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hm, one_mul]

private theorem lifted_chart (x : Params) :
    ∃ (d : Fin 4 → ℂ) (g : (ℂ × ℂ) →ₗ[ℝ] ℝ), ∀ s : Perm,
      (aeval x (matching s)).re = g (DenseNodes.liftedVertex 0 1 2 d s) := by
  refine ⟨x ∘ nodeIndex, DenseNodes.coordinateFunctional ![(x 4).re,-(x 4).im,(x 5).re,-(x 5).im], ?_⟩
  intro s
  let P := x (nodeIndex (s 0)) * (1+x (nodeIndex (s 1)))
  let Q := P*x (nodeIndex (s 2))
  have h : aeval x (matching s) = x 4*P+x 5*Q := by
    rw [eval_matching]
    change P*(x 4+x 5*x (nodeIndex (s 2))) = _
    dsimp only [Q]
    ring
  change (aeval x (matching s)).re = DenseNodes.coordinateFunctional _ (P,Q)
  rw [h, DenseNodes.coordinate_apply]
  simp [Complex.add_re, Complex.mul_re]
  ring

/-- Starting from the lifted vertices for an arbitrary real functional, reach
seven contacts while keeping the same reference permutation and strict excess. -/
theorem reach (U : Unitary4) (p : Perm) (c : Fin 4 → ℂ) (f : (ℂ × ℂ) →ₗ[ℝ] ℝ)
    (hmax : ∀ s, f (DenseNodes.liftedVertex 0 1 2 c s) ≤ f (DenseNodes.liftedVertex 0 1 2 c p))
    (hstrict : f (DenseNodes.liftedVertex 0 1 2 c p) < ∑ s, weight U s * f (DenseNodes.liftedVertex 0 1 2 c s)) :
    ∃ (d : Fin 4 → ℂ) (g : (ℂ × ℂ) →ₗ[ℝ] ℝ),
      (∀ s, g (DenseNodes.liftedVertex 0 1 2 d s) ≤ g (DenseNodes.liftedVertex 0 1 2 d p)) ∧
      g (DenseNodes.liftedVertex 0 1 2 d p) < ∑ s, weight U s * g (DenseNodes.liftedVertex 0 1 2 d s) ∧
      7 ≤ (Finset.univ.filter fun s =>
        g (DenseNodes.liftedVertex 0 1 2 d s) = g (DenseNodes.liftedVertex 0 1 2 d p)).card := by
  classical
  obtain ⟨α, β, hf⟩ := SpectralContact.exists_coefficients f
  let x : Params := ![c 0, c 1, c 2, c 3, α, β]
  have hnodes : x ∘ nodeIndex = c := by funext i; fin_cases i <;> rfl
  have hx (s : Perm) : (aeval x (matching s)).re = f (DenseNodes.liftedVertex 0 1 2 c s) := by
    obtain ⟨i, rfl⟩ := BlockGapRelabel.permutationEquiv.surjective s
    rw [eval_matching, hnodes, show x 4 = α from rfl, show x 5 = β from rfl]
    exact (hf c i).symm
  let bad (z : Params) := (∀ s, height p s z ≤ 0) ∧ 0 < (aeval z (excess U p)).re
  have start : bad x := by
    constructor
    · simpa only [height, centered, map_sub, Complex.sub_re, hx, sub_nonpos] using hmax
    · simpa only [excess_value, hx, sub_pos] using hstrict
  obtain ⟨y, ⟨hy, he⟩, hcard⟩ := reach_seven (contacts p) bad
    (fun z hz hs => by
      obtain ⟨v, hv, hp, hnew⟩ := CurveContactGrowth.grow_below_seven U p z hz.1 hz.2 hs
      exact ⟨v, ⟨hv, hp⟩, hnew⟩) ⟨x, start⟩
  obtain ⟨d, g, hscore⟩ := lifted_chart y
  refine ⟨d, g, ?_, ?_, ?_⟩
  · simpa only [height, centered, map_sub, Complex.sub_re, hscore, sub_nonpos] using hy
  · simpa only [excess_value, hscore, sub_pos] using he
  · have hc : contacts p y = Finset.univ.filter (fun s =>
        g (DenseNodes.liftedVertex 0 1 2 d s) = g (DenseNodes.liftedVertex 0 1 2 d p)) := by
      ext s
      simp only [mem_contacts, height, centered, map_sub, Complex.sub_re, hscore, sub_eq_zero,
        Finset.mem_filter, Finset.mem_univ, true_and]
    simpa only [hc] using hcard

end OMA.MDO4.SevenContactGrowthStep
