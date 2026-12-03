import MDO4.GaleFourierHeightTwo
import MDO4.GaleIndexedGap

/-! A degree-ten height numerator in the fourteen real matching coordinates. -/
namespace OMA.MDO4.GaleHeightNumerator

open scoped BigOperators Matrix
open GaleCubicHeight (heightCoefficient κ slopes)
open GaleFourierChart (chart basisData constantTimesTwelve parametersTimesTwelve S T)
open GaleIndexedQuartic (indexedQuartic rectangleValues cells termSign termIndices)
open GaleMatchingCoordinates (extend linear)
open SpectralCubic (coordinates cubic ones quadratic)

variable {R : Type*} [CommRing R]

def halfQuadratic (u : Fin 13 → R) : R := 4 * κ (u 0) (u 1) (u 2) (u 3)

def matchingFactor (u : Fin 13 → R) : R := -2 * (u 0+u 1+u 2)

/-- The matching cubic divided by six, expressed with integer coefficients. -/
def height (u : Fin 13 → R) : R :=
  4*(u 4*(u 8*u 12-u 9*u 11)-u 5*(u 7*u 12-u 9*u 10)+u 6*(u 7*u 11-u 8*u 10))+
    4*((u 0+u 1)*u 0*u 1-u 2*u 3*(u 2+u 3))-2*T u

theorem quadratic_eq (u : Fin 13 → R) : quadratic (chart u) = 2*halfQuadratic u := by
  rw [GaleFourierChart.quadratic_of_chart]
  simp only [halfQuadratic, κ]
  ring

theorem matching_eq (u : Fin 13 → R) : extend (chart u) 2 = matchingFactor u :=
  GaleFourierChart.matching_of_chart u

private def cubicTerms (x : Fin 14 → R) : R :=
  -x 0^2*x 6+x 0*x 1*x 5+x 0*x 1*x 6+2*x 0*x 2*x 6-x 0*x 3*x 6
  -x 0*x 4*x 6+x 0*x 5*x 6-x 0*x 6^2-x 0*x 6*x 7+x 0*x 6*x 8
  -x 0*x 6*x 10+x 0*x 6*x 12+x 0*x 6*x 13-x 0*x 8*x 13-x 1^2*x 5
  -x 1*x 2*x 5-x 1*x 2*x 6+x 1*x 3*x 5+x 1*x 4*x 5-x 1*x 5^2
  +x 1*x 5*x 6+x 1*x 5*x 7-x 1*x 5*x 8+x 1*x 5*x 10-x 1*x 5*x 12
  -x 1*x 5*x 13-x 1*x 7*x 10+x 1*x 7*x 13+x 1*x 8*x 10-x 2^2*x 6
  +x 2*x 3*x 6+x 2*x 4*x 6-x 2*x 5*x 6+x 2*x 6^2+x 2*x 6*x 7
  -x 2*x 6*x 8+x 2*x 6*x 10-x 2*x 6*x 13+x 2*x 8*x 13-x 2*x 9*x 11
  -x 3*x 4*x 5+x 3*x 5*x 13-x 3*x 6*x 10-x 3*x 7*x 13+x 3*x 9*x 10
  +x 4*x 5*x 8-x 4*x 6*x 7+x 4*x 7*x 11-x 4*x 8*x 10

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cubic_terms_eq (x : Fin 14 → R) : cubic x = 6*cubicTerms x := by
  simp [cubic, SpectralCubic.polar, SpectralMatching.hessian, Matrix.mulVec, dotProduct,
    SpectralMatching.sum14, cubicTerms]
  ring!

private theorem chart_entries (u : Fin 13 → R) : chart u =
    ![u 0+u 4+u 8+u 12, -u 2-u 3+u 6+u 8+u 10, u 3+u 5+u 7+u 12,
      u 1+u 5+u 9+u 10, -u 0-u 1+u 6+u 7+u 11, -u 2-u 3-u 6+u 8-u 10,
      u 0-u 4+u 8-u 12, -u 0-u 1-u 6+u 7-u 11, u 2-u 4+u 9-u 11,
      u 3-u 5+u 7-u 12, u 1+u 5-u 9-u 10, u 3+u 5-u 7-u 12,
      u 0+u 4-u 8-u 12, u 2-u 4-u 9+u 11] := by
  funext i
  fin_cases i <;> norm_num [chart, basisData, Fin.sum_univ_succ, Fin.sum_univ_zero] <;> ring!

set_option maxRecDepth 15000 in
set_option maxHeartbeats 6000000 in
theorem cubic_eq (u : Fin 13 → R) : cubic (chart u) = 6*height u := by
  rw [cubic_terms_eq, chart_entries]
  simp [cubicTerms, height, T]
  ring!

def chartCoefficient (u : Fin 13 → R) (i : Fin 5) : R :=
  heightCoefficient (rectangleValues (chart u)) (slopes (u 0) (u 1) (u 2) (u 3)) i

def middle (u : Fin 13 → R) : R := 24*halfQuadratic u*S u-48*matchingFactor u*T u

def leading (u : Fin 13 → R) : R := -24*matchingFactor u

/-- The height numerator on the Fourier chart, with the selected matching factor retained. -/
def chartNumerator (u : Fin 13 → R) : R :=
  halfQuadratic u*chartCoefficient u 0+height u*chartCoefficient u 1+
    height u^2*middle u+height u^3*leading u

/-- The same homogeneous integer formula on the fourteen matching coordinates.
The input is multiplied by twelve before taking its Fourier parameters. -/
def numerator (g : Fin 14 → R) : R := chartNumerator (parametersTimesTwelve g)

theorem numerator_add_constant (g : Fin 14 → R) (s : R) :
    numerator (fun i => s+g i) = numerator g := by
  rw [numerator, numerator, GaleFourierChart.parametersTimesTwelve_add_constant]

theorem chart_pencil (u : Fin 13 → ℝ) (t : ℝ) :
    indexedQuartic (t • ones - chart u) = chartCoefficient u 0+t*chartCoefficient u 1+
      t^2*(halfQuadratic u*middle u)+t^3*(halfQuadratic u^2*leading u) := by
  have hshift : t • ones - chart u = fun i => t-chart u i := by
    funext i
    simp [ones]
  have hc := GaleFourierChart.heightCoefficient_two u
  dsimp only at hc
  rw [quadratic_eq, matching_eq, show 2*halfQuadratic u/2=halfQuadratic u by ring] at hc
  rw [hshift, GaleFourierChart.indexedQuartic_cubic, hc, quadratic_eq, matching_eq]
  simp only [chartCoefficient, middle, leading]
  ring

/-- The exact numerator at an actual height is the original quartic times k. -/
theorem chartNumerator_eq_mul_quartic (u : Fin 13 → ℝ) (t : ℝ)
    (hh : height u = halfQuadratic u*t) :
    chartNumerator u = halfQuadratic u * indexedQuartic (t • ones - chart u) := by
  rw [chartNumerator, chart_pencil, hh]
  ring

private def constantTerm (x : Fin 6 → R) : R :=
  let a := x 0*x 1
  let b := x 2*x 3
  let c := x 4*x 5
  (a-b-c)^2-4*b*c

private def linearTerm (x y : Fin 6 → R) : R :=
  let a := x 0*x 1
  let b := x 2*x 3
  let c := x 4*x 5
  let m := fun i j => x i*y j+y i*x j
  2*(a-b-c)*(m 0 1-m 2 3-m 4 5)-4*(b*m 4 5+m 2 3*c)

private theorem coefficient_zero (x y : Fin 35 → R) :
    heightCoefficient x y 0 = ∑ r, (termSign r : R)*constantTerm (x ∘ termIndices r) := rfl

private theorem coefficient_one (x y : Fin 35 → R) :
    heightCoefficient x y 1 = ∑ r, (termSign r : R)*linearTerm (x ∘ termIndices r) (y ∘ termIndices r) := rfl

private theorem constant_scale (x y : Fin 35 → R) (a : R) :
    heightCoefficient (a^2 • x) (a • y) 0 = a^8*heightCoefficient x y 0 := by
  simp only [coefficient_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  simp only [constantTerm, Function.comp_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem linear_scale (x y : Fin 35 → R) (a : R) :
    heightCoefficient (a^2 • x) (a • y) 1 = a^7*heightCoefficient x y 1 := by
  simp only [coefficient_one, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  simp only [linearTerm, Function.comp_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem extend_scale (g : Fin 14 → R) (a : R) (m : Fin 105) :
    extend (a • g) m = a*extend g m := by
  simp only [extend, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem rectangle_scale (g : Fin 14 → R) (a : R) :
    rectangleValues (a • g) = a^2 • rectangleValues g := by
  funext i
  simp only [rectangleValues, extend_scale, Pi.smul_apply, smul_eq_mul]
  ring

private theorem slopes_scale (u : Fin 13 → R) (a : R) :
    slopes ((a • u) 0) ((a • u) 1) ((a • u) 2) ((a • u) 3) = a • slopes (u 0) (u 1) (u 2) (u 3) := by
  funext i
  fin_cases i <;> simp [slopes, smul_eq_mul] <;> ring

private theorem halfQuadratic_scale (u : Fin 13 → R) (a : R) :
    halfQuadratic (a • u) = a^2*halfQuadratic u := by
  simp only [halfQuadratic, κ, Pi.smul_apply, smul_eq_mul]
  ring

private theorem height_scale (u : Fin 13 → R) (a : R) : height (a • u) = a^3*height u := by
  simp only [height, T, Pi.smul_apply, smul_eq_mul]
  ring

private theorem middle_scale (u : Fin 13 → R) (a : R) : middle (a • u) = a^4*middle u := by
  simp only [middle, halfQuadratic_scale, matchingFactor, S, T, κ, Pi.smul_apply, smul_eq_mul]
  ring

private theorem leading_scale (u : Fin 13 → R) (a : R) : leading (a • u) = a*leading u := by
  simp only [leading, matchingFactor, Pi.smul_apply, smul_eq_mul]
  ring

theorem chartNumerator_smul (u : Fin 13 → R) (a : R) :
    chartNumerator (a • u) = a^10*chartNumerator u := by
  simp only [chartNumerator, chartCoefficient, GaleFourierChart.chart_smul, rectangle_scale,
    slopes_scale, constant_scale, linear_scale, halfQuadratic_scale, height_scale, middle_scale,
    leading_scale]
  ring

theorem numerator_smul (g : Fin 14 → R) (a : R) : numerator (a • g) = a^10*numerator g := by
  have h : parametersTimesTwelve (a • g) = a • parametersTimesTwelve g := by
    funext i
    simp only [GaleFourierChart.parametersTimesTwelve_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [numerator, numerator, h, chartNumerator_smul]

/-- Fixed-denominator clearing multiplies the Fourier numerator by exactly twelve to the tenth power. -/
theorem numerator_eq_scaled (g : Fin 14 → ℝ) :
    numerator g = (12:ℝ)^10*chartNumerator ((1/12:ℝ) • parametersTimesTwelve g) := by
  have h : (12:ℝ) • ((1/12:ℝ) • parametersTimesTwelve g) = parametersTimesTwelve g := by
    rw [smul_smul, show (12:ℝ)*(1/12)=1 by norm_num, one_smul]
  exact (congrArg chartNumerator h.symm).trans (chartNumerator_smul _ _)

/-- A common root of the scalar height equation and the original quartic forces the numerator to vanish. -/
theorem numerator_zero_of_equations (g : Fin 14 → ℝ) (t : ℝ)
    (hh : cubic g/6 = (quadratic g/2)*t) (hz : indexedQuartic (t • ones - g) = 0) :
    numerator g = 0 := by
  let s := constantTimesTwelve g / 12
  let u := (1/12:ℝ) • parametersTimesTwelve g
  have heq : t • ones - g = (t-s) • ones - chart u := by
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ones, mul_one]
    rw [GaleFourierChart.decompose g i]
    change t-(s+chart u i)=t-s-chart u i
    ring
  have hc : cubic (t • ones - g) = 0 := by
    rw [SpectralCubic.cubic_negShift]
    linear_combination -6*hh
  rw [heq, SpectralCubic.cubic_negShift, quadratic_eq, cubic_eq] at hc
  have hchart : height u = halfQuadratic u*(t-s) := by linear_combination -hc/6
  rw [heq] at hz
  rw [numerator_eq_scaled]
  change (12:ℝ)^10 * chartNumerator u = 0
  rw [chartNumerator_eq_mul_quartic u (t-s) hchart, hz, mul_zero, mul_zero]

/-- A real gap coming from any rank-two complex realization has zero height numerator. -/
theorem numerator_zero_of_rank_two (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.rank ≤ 2)
    (g : Fin 14 → ℝ) (t : ℝ) (hs : (fun i => (coordinates A i).re) = t • ones - g) :
    numerator g = 0 :=
  numerator_zero_of_equations g t (GaleQuarticHeight.height_of_rank_two A hA g t hs)
    (hs ▸ GaleIndexedGap.zero_on_scores A hA)

section Map

variable {K : Type*} [CommRing K]

private theorem map_rectangle (f : R →+* K) (g : Fin 14 → R) :
    f ∘ rectangleValues g = rectangleValues (f ∘ g) := by
  funext i
  simp [rectangleValues, extend]

private theorem map_chart (f : R →+* K) (u : Fin 13 → R) : f ∘ chart u = chart (f ∘ u) := by
  funext i
  simp [chart]

private theorem map_slopes (f : R →+* K) (a b c d : R) :
    f ∘ slopes a b c d = slopes (f a) (f b) (f c) (f d) := by
  funext i
  fin_cases i <;> simp [slopes, map_ofNat]

private theorem map_lowerCoefficient (f : R →+* K) (u : Fin 13 → R) (i : Fin 5)
    (hi : i=0 ∨ i=1) : f (chartCoefficient u i) = chartCoefficient (f ∘ u) i := by
  have h (x y : Fin 35 → R) :
      f (heightCoefficient x y i) = heightCoefficient (f ∘ x) (f ∘ y) i := by
    rcases hi with rfl | rfl <;> simp [coefficient_zero, coefficient_one, constantTerm,
      linearTerm, Function.comp_def, map_ofNat]
  simp only [chartCoefficient, h, map_rectangle, map_chart, map_slopes, Function.comp_apply]

theorem chartNumerator_map (f : R →+* K) (u : Fin 13 → R) :
    f (chartNumerator u) = chartNumerator (f ∘ u) := by
  have h₀ := map_lowerCoefficient f u 0 (Or.inl rfl)
  have h₁ := map_lowerCoefficient f u 1 (Or.inr rfl)
  simp only [chartNumerator, halfQuadratic, height, middle, leading, matchingFactor, κ, S, T,
    Function.comp_apply, map_add, map_sub, map_mul, map_pow, map_ofNat, map_neg, h₀, h₁]

/-- The integral numerator gives the same value after casting the score to a larger ring. -/
theorem numerator_map (f : R →+* K) (g : Fin 14 → R) : f (numerator g) = numerator (f ∘ g) := by
  have h : f ∘ parametersTimesTwelve g = parametersTimesTwelve (f ∘ g) := by
    funext i
    simp [GaleFourierChart.parametersTimesTwelve_apply, Function.comp_def]
  simp only [numerator, chartNumerator_map, h]

end Map

end OMA.MDO4.GaleHeightNumerator
