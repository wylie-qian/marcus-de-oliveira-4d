import MDO4.SixPrincipalSingletonHarmonicData
import MDO4.SixPrincipalSingletonCosts
import MDO4.HarmonicPrincipalBudget
import MDO4.ThreeAxisBudget

/-! Strict positivity when the first principal coefficient is at least one. -/

namespace OMA.MDO4.SixPrincipalSingletonHarmonic

open scoped BigOperators
open SpectralOrbit (Unitary4)
open SixPrincipalSingletonCosts (axes Within)
open SixPrincipalSingletonHarmonicData (chart clearing numerator term_bound signs)
open LaurentSection (Represents scalarProduct cleared_value)
open SectionExpression (Expr)
open SectionPolynomial (value)
open FiveChamberCertificate (constant)
open FiveChamberCoordinates (replace replace_value)

private def principalMap : Fin 3 ↪ Fin 6 := ⟨![0,1,2],by decide +kernel⟩

private def original : Expr 6 := .table (SixSectionData.terms 2)

private noncomputable def principalFace (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  Function.update (Function.update (Function.update x 3 0) 4 0) 5 0

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem principalFace_pos (U : Unitary4) (x : Fin 6 → ℝ) (hx : ∀ i, 0 ≤ x i) (h : Within U x) :
    0 < value (principalFace x) (SixSectionData.terms 2) := by
  let face := Expr.table (SectionEmbedding.liftTable principalMap (TripleSectionData.terms 0))
  let cut := replace 3 (constant 0) (replace 4 (constant 0) (replace 5 (constant 0) original))
  have heq : cut.value x = face.value x :=
    SectionExpression.value_eq_of_check 3 cut face (by decide +kernel) x
  have hp := FiveChamberGenerators.lift_pos U 0 (TripleSectionData.axes 0) axes principalMap
    principalMap.injective (by decide +kernel) _ (fun V v hv hc => ThreeAxisBudget.evaluate_pos V 0 v hv hc)
    x hx h
  change 0 < face.value x at hp
  rw [← heq] at hp
  simpa only [cut,replace_value,FiveChamberCertificate.constant_value,Int.cast_zero,
    original,principalFace,Expr.value] using hp

private theorem denominators (z : Fin 6 → ℝ) (i : Fin 6) :
    scalarProduct chart z (chart.denominator i) =
      let N := (1+z 0)*(1+z 1+z 2)
      (![1,N,N,N*(1+z 3)*(1+z 5),N*(1+z 3)*(1+z 5),N*(1+z 3)*z 4] : Fin 6 → ℝ) i := by
  fin_cases i <;> simp [scalarProduct,chart,Fin.prod_univ_succ,Expr.value] <;> ring

private theorem coordinateNumerators (z : Fin 6 → ℝ) (i : Fin 6) :
    scalarProduct chart z (chart.numerator i) =
      let W := z 3*(1+z 4)
      (![1+z 0,z 1,z 2,W*z 5,W,W] : Fin 6 → ℝ) i := by
  fin_cases i <;> simp [scalarProduct,chart,Fin.prod_univ_succ,Expr.value]
  all_goals ring

private theorem chart_rep (x z : Fin 6 → ℝ) (hz : ∀ i, 0 ≤ z i) (hr : 0 < z 4)
    (ha : x 0 = 1+z 0)
    (hb : x 1*((1+z 0)*(1+z 1+z 2)) = z 1) (hc : x 2*((1+z 0)*(1+z 1+z 2)) = z 2)
    (hd : x 3*(((1+z 0)*(1+z 1+z 2))*(1+z 3)*(1+z 5)) = z 3*(1+z 4)*z 5)
    (he : x 4*(((1+z 0)*(1+z 1+z 2))*(1+z 3)*(1+z 5)) = z 3*(1+z 4))
    (hf : x 5*(((1+z 0)*(1+z 1+z 2))*(1+z 3)*z 4) = z 3*(1+z 4)) : Represents chart x z := by
  have h₀ := hz 0
  have h₁ := hz 1
  have h₂ := hz 2
  have h₃ := hz 3
  have h₅ := hz 5
  constructor
  · intro i
    rw [denominators]
    have hN : 0 < (1+z 0)*(1+z 1+z 2) := by positivity
    have hT : 0 < 1+z 3 := by positivity
    have hW : 0 < 1+z 5 := by positivity
    fin_cases i
    · exact zero_lt_one
    · exact hN
    · exact hN
    · exact mul_pos (mul_pos hN hT) hW
    · exact mul_pos (mul_pos hN hT) hW
    · exact mul_pos (mul_pos hN hT) hr
  · intro i
    rw [denominators,coordinateNumerators]
    fin_cases i
    · simpa using ha
    · exact hb
    · exact hc
    · exact hd
    · exact he
    · exact hf

private theorem parameters (x : Fin 6 → ℝ) (hx : ∀ i, 0 < x i) (ha : 1 ≤ x 0)
    (h : x 0*(x 1+x 2+(x 3+x 4)*x 5/(x 3+x 4+x 5)) < 1) :
    ∃ z : Fin 6 → ℝ, (∀ i, 0 ≤ z i) ∧ 0 < z 4 ∧ Represents chart x z ∧
      Represents chart (principalFace x) (Function.update z 3 0) := by
  let a := x 0
  let b := x 1
  let c := x 2
  let s := x 3+x 4
  let f := x 5
  let u := 1-a*(b+c)
  let y := a*b/u
  let v := a*c/u
  let w := x 3/x 4
  have hs : 0 < s := add_pos (hx 3) (hx 4)
  have hf : 0 < f := hx 5
  have h₀ : 0 < a := hx 0
  have hcost : a*(b+c+s*f/(s+f)) < 1 := h
  have hu : 0 < u := by
    have hpart : 0 ≤ a*(s*f/(s+f)) := mul_nonneg h₀.le (div_nonneg (mul_nonneg hs.le hf.le) (add_nonneg hs.le hf.le))
    dsimp only [u]
    nlinarith only [hcost,hpart]
  obtain ⟨t,r,ht,hr,hS,hF⟩ := HarmonicPrincipalBudget.parameters h₀ hs hf hcost
  change s*(a*(1+t)) = u*t*(1+r) at hS
  change f*(a*(1+t))*r = u*t*(1+r) at hF
  have hy : 0 ≤ y := div_nonneg (mul_nonneg h₀.le (hx 1).le) hu.le
  have hv : 0 ≤ v := div_nonneg (mul_nonneg h₀.le (hx 2).le) hu.le
  have hw : 0 ≤ w := div_nonneg (hx 3).le (hx 4).le
  have hN : a*(1+y+v) = a/u := by
    dsimp only [y,v]
    field_simp [hu.ne']
    dsimp only [u]
    ring
  have hD : x 3*(1+w) = s*w := by
    dsimp only [w,s]
    field_simp [(hx 4).ne']
    ring
  have hE : x 4*(1+w) = s := by
    dsimp only [w,s]
    field_simp [(hx 4).ne']
    ring
  have hscaled : s*(a/u)*(1+t) = t*(1+r) := by
    apply (mul_left_cancel₀ hu.ne' : u* _ = u* _ → _)
    calc
      _ = s*(a*(1+t)) := by field_simp [hu.ne']
      _ = _ := by rw [hS]; ring
  have hcrossed : f*(a/u)*(1+t)*r = t*(1+r) := by
    apply (mul_left_cancel₀ hu.ne' : u* _ = u* _ → _)
    calc
      _ = f*(a*(1+t))*r := by field_simp [hu.ne']
      _ = _ := by rw [hF]; ring
  let z : Fin 6 → ℝ := ![a-1,y,v,t,r,w]
  have hz : ∀ i, 0 ≤ z i := by
    intro i
    fin_cases i
    · exact sub_nonneg.mpr ha
    · exact hy
    · exact hv
    · exact ht.le
    · exact hr.le
    · exact hw
  have ha' : x 0 = 1+z 0 := by change a = 1+(a-1); ring
  have hN' : (1+z 0)*(1+z 1+z 2) = a/u := by
    change (1+(a-1))*(1+y+v) = a/u
    rw [show 1+(a-1) = a by ring,hN]
  have hb' : x 1*((1+z 0)*(1+z 1+z 2)) = z 1 := by
    rw [hN']; change b*(a/u) = a*b/u; ring
  have hc' : x 2*((1+z 0)*(1+z 1+z 2)) = z 2 := by
    rw [hN']; change c*(a/u) = a*c/u; ring
  have hd' : x 3*(((1+z 0)*(1+z 1+z 2))*(1+z 3)*(1+z 5)) = z 3*(1+z 4)*z 5 := by
    rw [hN']; change x 3*(a/u*(1+t)*(1+w)) = t*(1+r)*w
    calc
      _ = (x 3*(1+w))*(a/u)*(1+t) := by ring
      _ = (s*(a/u)*(1+t))*w := by rw [hD]; ring
      _ = _ := by rw [hscaled]
  have he' : x 4*(((1+z 0)*(1+z 1+z 2))*(1+z 3)*(1+z 5)) = z 3*(1+z 4) := by
    rw [hN']; change x 4*(a/u*(1+t)*(1+w)) = t*(1+r)
    calc
      _ = (x 4*(1+w))*(a/u)*(1+t) := by ring
      _ = _ := by rw [hE,hscaled]
  have hf' : x 5*(((1+z 0)*(1+z 1+z 2))*(1+z 3)*z 4) = z 3*(1+z 4) := by
    rw [hN']
    change f*(a/u*(1+t)*r) = t*(1+r)
    simpa only [mul_assoc] using hcrossed
  refine ⟨z,hz,hr,chart_rep x z hz hr ha' hb' hc' hd' he' hf',?_⟩
  let q := Function.update z 3 0
  have hq (i : Fin 6) : 0 ≤ q i := by
    by_cases hi : i = 3
    · subst i; simp [q]
    · simpa only [q,Function.update_of_ne hi] using hz i
  have hq₄ : 0 < q 4 := by
    have hz₄ : 0 < z 4 := hr
    simpa [q] using hz₄
  apply chart_rep (principalFace x) q hq hq₄
  · simpa [principalFace,q] using ha'
  · simpa [principalFace,q] using hb'
  · simpa [principalFace,q] using hc'
  · simp [principalFace,q]
  · simp [principalFace,q]
  · simp [principalFace,q]

private theorem clearing_pos (z : Fin 6 → ℝ) (hz : ∀ i, 0 ≤ z i) (hr : 0 < z 4) :
    0 < scalarProduct chart z clearing := by
  have h₀ := hz 0
  have h₁ := hz 1
  have h₂ := hz 2
  have h₃ := hz 3
  have h₅ := hz 5
  simp [scalarProduct,chart,clearing,Fin.prod_univ_succ,Expr.value]; positivity

/-- Exact packed coefficient signs and the principal face give the large-coefficient region. -/
theorem evaluate_pos (U : Unitary4) (x : Fin 6 → ℝ) (hx : ∀ i, 0 < x i) (h : Within U x)
    (ha : 1 ≤ x 0) : 0 < value x (SixSectionData.terms 2) := by
  obtain ⟨z,hz,hr,hrep,hface⟩ := parameters x hx ha (SixPrincipalSingletonCosts.harmonic U x hx h)
  let z₀ := Function.update z 3 0
  have hle : ∀ i, z₀ i ≤ z i := by
    intro i
    by_cases hi : i = 3
    · subst i; simpa [z₀] using hz 3
    · simp [z₀,hi]
  have hz₀ : ∀ i, 0 ≤ z₀ i := by
    intro i
    by_cases hi : i = 3
    · subst i; simp [z₀]
    · simpa [z₀,hi] using hz i
  have hr₀ : 0 < z₀ 4 := by simpa [z₀] using hr
  have hmono := SectionExpression.monotone_of_checkNonnegative 35 numerator signs z₀ z hz₀ hle
  have hanchor : 0 < numerator.value z₀ := by
    rw [numerator,cleared_value chart clearing _ _ _ hface term_bound]
    exact mul_pos (clearing_pos z₀ hz₀ hr₀) (principalFace_pos U x (fun i => (hx i).le) h)
  have hp := hanchor.trans_le hmono
  rw [numerator,cleared_value chart clearing _ _ _ hrep term_bound] at hp
  exact (mul_pos_iff_of_pos_left (clearing_pos z hz hr)).mp hp

end OMA.MDO4.SixPrincipalSingletonHarmonic
