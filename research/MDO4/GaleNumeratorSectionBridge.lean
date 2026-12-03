import MDO4.GaleHeightNumerator
import MDO4.GaleEvaluationCorrect
import MDO4.GaleCanonicalMatching

/-! The integral height numerator and the established cleared matching evaluator. -/
namespace OMA.MDO4.GaleNumeratorSection

open scoped BigOperators Matrix
open Matrix
open GaleCubicHeight (heightCoefficient slopes κ)
open GaleFourierChart (chart actualSlope parametersTimesTwelve constantTimesTwelve)
open GaleHeightNumerator (chartNumerator numerator halfQuadratic height chartCoefficient middle leading)
open GaleIndexedQuartic (indexedQuartic rectangleValues cells termSign termIndices)
open GaleMatchingCoordinates (extend)
open SpectralCubic (ones quadratic cubic polar)

variable {R : Type*} [CommRing R]

private theorem extend_smul (a : R) (g : Fin 14 → R) (m : Fin 105) :
    extend (a • g) m = a * extend g m := by
  simp only [extend, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem rectangle_smul (a : R) (g : Fin 14 → R) (j : Fin 35) :
    rectangleValues (a • g) j = a^2 * rectangleValues g j := by
  simp only [rectangleValues, extend_smul]
  ring

private theorem slope_smul (a : R) (g : Fin 14 → R) (j : Fin 35) :
    actualSlope (a • g) j = a * actualSlope g j := by
  unfold actualSlope
  split <;> simp [extend_smul]

private theorem coefficient_grade (a : R) (u v : Fin 35 → R) (i : Fin 5) :
    heightCoefficient (a^2 • u) (a • v) i = a^(8-i.val) * heightCoefficient u v i := by
  let pair := fun (x y : Fin 35 → R) (r : Fin 48) (j k : Fin 6) =>
    GaleQuarticHeight.pairCoefficients (x (termIndices r j)) (y (termIndices r j))
      (x (termIndices r k)) (y (termIndices r k))
  let piece := fun (x y : Fin 35 → R) (r : Fin 48) =>
    GaleQuarticHeight.discriminantCoefficients (pair x y r 0 1) (pair x y r 2 3) (pair x y r 4 5) i
  change (∑ r, (termSign r : R)*piece (a^2 • u) (a • v) r) =
    a^(8-i.val) * ∑ r, (termSign r : R)*piece u v r
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  fin_cases i <;>
    norm_num [piece, pair, GaleQuarticHeight.discriminantCoefficients, GaleQuarticHeight.pairCoefficients,
      smul_eq_mul, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] <;> ring

private theorem cleared_chart (u : Fin 13 → ℝ) :
    indexedQuartic (height u • ones - halfQuadratic u • chart u) =
      halfQuadratic u^7*chartNumerator u := by
  let g := chart u
  let k := halfQuadratic u
  let h := height u
  let r := rectangleValues g
  let v := slopes (u 0) (u 1) (u 2) (u 3)
  have ha (j : Fin 35) :
      rectangleValues (h • ones - k • g) j = (k^2 • r) j+h*(k • v) j := by
    have hz : (h • ones - k • g) = fun i => h - (k • g) i := by
      funext i
      simp [ones]
    rw [hz, GaleFourierChart.rectangle_affine, rectangle_smul, slope_smul]
    simp only [Pi.smul_apply, smul_eq_mul, r, v, g, GaleFourierChart.actualSlope_chart]
  have h₂ : heightCoefficient r v 2 = k*middle u := by
    have hc := GaleFourierChart.heightCoefficient_two u
    dsimp only at hc
    rw [GaleHeightNumerator.quadratic_eq, GaleHeightNumerator.matching_eq,
      show 2*halfQuadratic u/2=halfQuadratic u by ring] at hc
    exact hc
  have h₃ : heightCoefficient r v 3 = k^2*leading u := by
    have hw := GaleFourierChart.weighted_rectangles g
    rw [show g=chart u from rfl, GaleHeightNumerator.quadratic_eq] at hw
    have hw' : GaleCubicHeight.addConst r = 3*k := by linarith only [hw]
    rw [GaleCubicHeight.heightCoefficient_three, GaleCubicHeight.cubic_from_slopes, hw']
    simp only [leading, GaleHeightNumerator.matchingFactor, k, halfQuadratic]
    ring
  have h₄ : heightCoefficient r v 4 = 0 := by
    rw [GaleCubicHeight.heightCoefficient_four, GaleCubicHeight.fourth_from_slopes]
  rw [GaleCubicHeight.indexedQuartic_affine _ _ _ h ha]
  simp only [coefficient_grade, h₂, h₃, h₄, mul_zero, add_zero,
    chartNumerator, chartCoefficient, r, v, g, h, k]
  norm_num
  ring

private theorem quadratic_translate (g : Fin 14 → ℝ) (a : ℝ) :
    quadratic (g+a • ones) = quadratic g := by
  have hz : ones ⬝ᵥ (SpectralMatching.hessian ones *ᵥ g) = 0 := by
    change polar ones ones g = 0
    rw [SpectralCubic.polar_exchange_outer]
    simp [polar, SpectralCubic.hessian_ones_mulVec_ones]
  unfold quadratic polar
  rw [mulVec_add, mulVec_smul, SpectralCubic.hessian_ones_mulVec_ones, smul_zero, add_zero,
    add_dotProduct, smul_dotProduct, hz, smul_zero, add_zero]

private theorem cubic_translate (g : Fin 14 → ℝ) (a : ℝ) :
    cubic (g+a • ones) = cubic g+3*a*quadratic g := by
  have h₀ : cubic (ones : Fin 14 → ℝ) = 0 := by
    simp [cubic, polar, SpectralCubic.hessian_ones_mulVec_ones]
  have h₁ : polar ones g ones = 0 := by
    rw [SpectralCubic.polar_exchange_last, SpectralCubic.polar_exchange_outer]
    simp [polar, SpectralCubic.hessian_ones_mulVec_ones]
  rw [SpectralCubic.cubic_add_smul, h₀, h₁]
  simp [quadratic]

/-- The cleared quartic agrees with the integral height numerator at every real score. -/
theorem cleared_numerator (g : Fin 14 → ℝ) :
    (12:ℝ)^10 * indexedQuartic ((cubic g/6) • ones - (quadratic g/2) • g) =
      (quadratic g/2)^7 * numerator g := by
  let u := (1/12:ℝ) • parametersTimesTwelve g
  let c := constantTimesTwelve g / 12
  have hg : g = chart u + c • ones := by
    funext i
    simpa only [u, c, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ones, mul_one, add_comm] using
      GaleFourierChart.decompose g i
  have hk : quadratic g/2 = halfQuadratic u := by
    rw [hg, quadratic_translate, GaleHeightNumerator.quadratic_eq]
    ring
  have hh : cubic g/6 = height u+c*halfQuadratic u := by
    rw [hg, cubic_translate, GaleHeightNumerator.cubic_eq, GaleHeightNumerator.quadratic_eq]
    ring
  have hy : (cubic g/6) • ones-(quadratic g/2) • g = height u • ones-halfQuadratic u • chart u := by
    rw [hh, hk, hg]
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, ones, mul_one]
    ring
  rw [hy, hk, cleared_chart, GaleHeightNumerator.numerator_eq_scaled]
  change (12:ℝ)^10 * (halfQuadratic u^7*chartNumerator u) = _
  ring

private theorem map_extend {S : Type*} [CommRing S] (f : R →+* S) (g : Fin 14 → R) (i : Fin 105) :
    f (extend g i) = extend (f ∘ g) i := by simp [extend]

private def indexedBody {K : Type*} [CommRing K] (r : Fin 35 → K) (j : Fin 48) : K :=
  let w := r ∘ termIndices j
  (termSign j : K)*((w 0*w 1-w 2*w 3-w 4*w 5)^2-4*(w 2*w 3)*(w 4*w 5))

private theorem map_quartic {S : Type*} [CommRing S] (f : R →+* S) (g : Fin 14 → R) :
    f (indexedQuartic g) = indexedQuartic (f ∘ g) := by
  change f (∑ j, indexedBody (rectangleValues g) j) = ∑ j, indexedBody (rectangleValues (f ∘ g)) j
  simp only [indexedBody, rectangleValues, Function.comp_apply, map_sum, map_mul, map_sub,
    map_pow, map_intCast, map_ofNat, map_extend]

private theorem map_ones {S : Type*} [CommRing S] (f : R →+* S) :
    f ∘ (ones : Fin 14 → R) = (ones : Fin 14 → S) := by funext i; simp [ones]

private theorem integral_cleared (g : Fin 14 → ℤ) :
    let k := quadratic g/2
    let h := cubic g/6
    (12:ℤ)^10 * indexedQuartic (fun i => h-k*g i) = k^7*numerator g := by
  let f := Int.castRingHom ℝ
  let k := quadratic g/2
  let h := cubic g/6
  obtain ⟨hk,hh⟩ := GaleIntegralHeight.exact_heights g
  have hK : f k = quadratic (f ∘ g)/2 := by
    have e := congrArg f hk
    have ep := SpectralEliminant.map_polar f g (ones : Fin 14 → ℤ) g
    rw [map_ones] at ep
    change f (quadratic g) = quadratic (f ∘ g) at ep
    rw [map_mul, map_ofNat, ep] at e
    change 2*f k = _ at e
    linarith only [e]
  have hH : f h = cubic (f ∘ g)/6 := by
    have e := congrArg f hh
    have ep : f (cubic g) = cubic (f ∘ g) := SpectralEliminant.map_polar f g g g
    rw [map_mul, map_ofNat, ep] at e
    change 6*f h = _ at e
    linarith only [e]
  have hy : f ∘ (fun i => h-k*g i) = (cubic (f ∘ g)/6) • ones-(quadratic (f ∘ g)/2) • (f ∘ g) := by
    funext i
    simp only [Function.comp_apply, map_sub, map_mul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      ones, mul_one, hH, hK]
  have hz := cleared_numerator (f ∘ g)
  rw [← hy, ← map_quartic, ← hK, ← GaleHeightNumerator.numerator_map] at hz
  change (12:ℝ)^10 * ((indexedQuartic (fun i => h-k*g i) : ℤ) : ℝ) =
    (k : ℝ)^7 * ((numerator g : ℤ) : ℝ) at hz
  exact_mod_cast hz

/-- A cross-product comparison with a nonzero old denominator gives the same signed value
for the true degree-ten numerator, with the selected matching and fixed scale retained. -/
theorem numerator_eq_of_cross {s : ℕ} (axes : Fin s → Fin 13) (x : Fin s → ℤ) (q : ℤ)
    (hd : (GaleSectionValue.scaledEvaluation axes x).2 ≠ 0)
    (hq : (GaleSectionValue.scaledEvaluation axes x).1 = (GaleSectionValue.scaledEvaluation axes x).2 * q) :
    numerator (GaleIndexedGap.gap axes x) =
      (-12:ℤ)*12^10*extend (GaleIndexedGap.gap axes x) 2*q := by
  let g := GaleIndexedGap.gap axes x
  let k := quadratic g/2
  let h := cubic g/6
  rw [GaleEvaluationCorrect.scaledEvaluation_eq] at hd hq
  change 12*k^6 * extend (fun i => h-k*g i) 2 ≠ 0 at hd
  change indexedQuartic (fun i => h-k*g i) = 12*k^6*extend (fun i => h-k*g i) 2*q at hq
  have hk : k ≠ 0 := by intro hz; simp [hz] at hd
  apply mul_left_cancel₀ (pow_ne_zero 7 hk)
  calc
    _ = 12^10 * indexedQuartic (fun i => h-k*g i) := (integral_cleared g).symm
    _ = _ := by rw [hq, GaleCanonicalMatching.shifted]; change _ = k^7*((-12:ℤ)*12^10*extend g 2*q); ring

end OMA.MDO4.GaleNumeratorSection
