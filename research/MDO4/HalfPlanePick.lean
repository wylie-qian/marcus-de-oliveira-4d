import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic

/-! The right half-plane Schwarz–Pick inequality along the positive real ray. -/

namespace OMA.MDO4.HalfPlanePick

open scoped Topology ComplexConjugate
open Set Metric

def right : Set ℂ := {w | 0 < w.re}

private noncomputable def chart (t : ℝ) (z : ℂ) := (t : ℂ)*(1+z)/(1-z)

private theorem chart_denom {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 1-z ≠ 0 := by
  intro he
  have hz1 := (sub_eq_zero.mp he).symm
  simpa [hz1] using mem_ball_zero_iff.mp hz

private theorem chart_maps {t : ℝ} (ht : 0 < t) : MapsTo (chart t) (ball 0 1) right := by
  intro z hz
  have hn := mem_ball_zero_iff.mp hz
  have hsq : Complex.normSq z < 1 := by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  have ident : (chart t z).re = t*(1-Complex.normSq z)/Complex.normSq (1-z) := by
    rw [chart,Complex.div_re,← add_div]
    congr 1
    simp [Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
    ring
  change 0 < (chart t z).re
  rw [ident]
  exact div_pos (mul_pos ht (sub_pos.mpr hsq)) (Complex.normSq_pos.mpr (chart_denom hz))

private theorem norm_relation (b w : ℂ) :
    Complex.normSq (w+conj b) = Complex.normSq (w-b) + 4*w.re*b.re := by
  simp [Complex.normSq_apply]
  ring

private theorem target_denom {b w : ℂ} (hb : 0 < b.re) (hw : 0 < w.re) : w+conj b ≠ 0 := by
  intro he
  have hw' := congrArg Complex.re he
  simp at hw'
  linarith

/-- Two-point Schwarz–Pick inequality at positive real arguments. -/
theorem ray_estimate (F : ℂ → ℂ) (hf : DifferentiableOn ℂ F right)
    (hpos : MapsTo F right right) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    Complex.normSq (F x-F t)*(x*t) ≤ (x-t)^2*(F x).re*(F t).re := by
  let b := F (t : ℂ)
  let D := ball (0 : ℂ) 1
  let T (z : ℂ) := F (chart t z)
  let G (z : ℂ) := (T z-b)/(T z+conj b)
  have hb : 0 < b.re := hpos ht
  have hT (z : ℂ) (hz : z ∈ D) : 0 < (T z).re := hpos (chart_maps ht hz)
  have hchart : DifferentiableOn ℂ (chart t) D := by
    have h1 : DifferentiableOn ℂ (fun _ : ℂ => (1 : ℂ)) D := by fun_prop
    have h2 : DifferentiableOn ℂ (fun _ : ℂ => (t : ℂ)) D := by fun_prop
    exact (h2.mul (h1.add differentiableOn_id)).div (h1.sub differentiableOn_id)
      (fun z hz => chart_denom hz)
  have hdiff : DifferentiableOn ℂ T D := hf.comp hchart (chart_maps ht)
  have hG : DifferentiableOn ℂ G D := (hdiff.sub_const _).div (hdiff.add_const _)
    (fun z hz => target_denom hb (hT z hz))
  have hball : MapsTo G D (closedBall 0 1) := by
    intro z hz
    rw [mem_closedBall,dist_zero_right]
    change ‖(T z-b)/(T z+conj b)‖ ≤ 1
    rw [norm_div,div_le_one (norm_pos_iff.mpr (target_denom hb (hT z hz)))]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Complex.sq_norm,Complex.sq_norm,norm_relation]
    nlinarith [mul_pos hb (hT z hz)]
  have hbase : G 0 = 0 := by simp [G,T,chart,b]
  let u : ℝ := (x-t)/(x+t)
  have hsum := add_pos hx ht
  have hu : ‖(u : ℂ)‖ < 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_lt]
    exact ⟨(lt_div_iff₀ hsum).mpr (by linarith),(div_lt_iff₀ hsum).mpr (by linarith)⟩
  have hu' : chart t (u : ℂ) = (x : ℂ) := by
    apply (div_eq_iff (chart_denom (mem_ball_zero_iff.mpr hu))).mpr
    dsimp [u]
    push_cast
    have hsum' : (x : ℂ)+t ≠ 0 := by exact_mod_cast hsum.ne'
    field_simp [hsum']
    ring
  have schwarz := Complex.norm_le_norm_of_mapsTo_ball hG hball hbase hu
  change ‖(F (chart t (u : ℂ))-F t)/(F (chart t (u : ℂ))+conj (F t))‖ ≤ ‖(u : ℂ)‖ at schwarz
  rw [hu',← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),Complex.sq_norm,Complex.sq_norm,
    Complex.normSq_div,Complex.normSq_ofReal] at schwarz
  have hw : 0 < (F x).re := hpos hx
  have bound := (div_le_iff₀ (Complex.normSq_pos.mpr (target_denom hb hw))).mp schwarz
  rw [norm_relation] at bound
  dsimp only [u] at bound
  field_simp [hsum.ne'] at bound
  nlinarith only [bound]

end OMA.MDO4.HalfPlanePick
