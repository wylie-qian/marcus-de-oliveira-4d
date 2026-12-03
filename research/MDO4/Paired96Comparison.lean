import MDO4.Paired96ChartMeaning
import MDO4.Paired96Anchor
import MDO4.Paired96Bounds

/-! Transfer the chart comparison through arbitrary simplex weights, including their faces. -/
namespace OMA.MDO4.Paired96Comparison

open Matrix Filter Set
open scoped BigOperators Topology
open Paired96Simplex (vertices threshold coordinate total capNumerator numerator denominator)
open Paired96Polynomial (marginTerms degrees fits)
open SectionPolynomial (Term value)

private def termValue (c : Fin 4) (w : Fin 4 → ℝ) (t : Fin 3 → ℝ) (p : Term 6) : ℝ :=
  (p.coefficient : ℝ)*∏ i, numerator c w t i^p.powers i * denominator c w t i^(degrees i-p.powers i)

private def rawValue (c : Fin 4) (w : Fin 4 → ℝ) (t : Fin 3 → ℝ) : ℝ :=
  (marginTerms.map (termValue c w t)).sum

private theorem raw_identity (c : Fin 4) (w : Fin 4 → ℝ) (t : Fin 3 → ℝ) (x : Fin 6 → ℝ)
    (hx : ∀ i, x i*denominator c w t i = numerator c w t i) :
    rawValue c w t = (∏ i, denominator c w t i^degrees i)*value x marginTerms := by
  have he (p : Term 6) (hp : p ∈ marginTerms) : termValue c w t p =
      (∏ i, denominator c w t i^degrees i)*((p.coefficient : ℝ)*∏ i, x i^p.powers i) := by
    have hi (i : Fin 6) : numerator c w t i^p.powers i * denominator c w t i^(degrees i-p.powers i) =
        denominator c w t i^degrees i*x i^p.powers i := by
      rw [← hx i,mul_pow,mul_assoc,← pow_add,add_comm (p.powers i),Nat.sub_add_cancel (fits p hp i)]
      exact mul_comm _ _
    simp only [termValue,hi,Finset.prod_mul_distrib]
    ring
  unfold rawValue
  generalize marginTerms = l at he ⊢
  induction l with
  | nil => simp [value]
  | cons p l ih =>
    simp only [List.map_cons,List.sum_cons,value,mul_add,he p List.mem_cons_self,
      ih (fun v hv => he v (List.mem_cons_of_mem _ hv))]

private theorem raw_gauge (c : Fin 4) (z : Fin 6 → ℝ) :
    rawValue c (Paired96ChartMeaning.weights z) (Paired96ChartMeaning.crossed z) =
    (LaurentSection.cleared (Paired96ChartData.chart c) Paired96ChartData.clearing marginTerms).value z := by
  unfold rawValue
  generalize marginTerms = l
  induction l with
  | nil => simp [LaurentSection.cleared,FiveChamberCertificate.constant_value]
  | cons p l ih =>
    change termValue c _ _ p + (l.map _).sum =
      (FiveChamberCertificate.constant p.coefficient : SectionExpression.Expr 6).value z*
      (LaurentSection.factors (Paired96ChartData.chart c)
        (CompactTail96Metrics.powers (Paired96ChartData.chart c) Paired96ChartData.clearing p)).value z +
        (LaurentSection.cleared (Paired96ChartData.chart c) Paired96ChartData.clearing l).value z
    rw [ih,FiveChamberCertificate.constant_value]
    congr 1
    rw [LaurentSection.factors_value,Paired96Bounds.powers_eq]
    unfold LaurentSection.scalarProduct termValue
    rw [Fin.prod_univ_add (a := 6) (b := 6),Finset.prod_mul_distrib]
    simp only [Fin.append_left,Fin.append_right,Paired96ChartData.chart,Fin.addCases_left,Fin.addCases_right,
      Paired96ChartMeaning.numerator_value,Paired96ChartMeaning.denominator_value]

private def scaleAt (c : Fin 4) (r : ℝ) (i : Fin 6) : ℝ :=
  Fin.addCases (m := 3) (n := 3) (fun _ => r) (fun j => if threshold j ≤ c then r else 1) i

private theorem total_mul (r : ℝ) (w : Fin 4 → ℝ) : total (r • w) = r*total w := by
  change 2*(∑ i, r*w i) = r*(2*∑ i, w i)
  rw [← Finset.mul_sum]
  ring

private theorem coord_mul (c : Fin 4) (r : ℝ) (w : Fin 4 → ℝ) (i : Fin 3) :
    coordinate c (r • w) i = r*coordinate c w i := by
  simp only [coordinate,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

private theorem cap_mul (c : Fin 4) (r : ℝ) (w : Fin 4 → ℝ) (i : Fin 3) :
    capNumerator c (r • w) i = r*capNumerator c w i := by
  simp [capNumerator,coord_mul,mul_add]

private theorem num_scale (c : Fin 4) (r : ℝ) (w : Fin 4 → ℝ) (t : Fin 3 → ℝ) (i : Fin 6) :
    numerator c (r • w) t i = scaleAt c r i*numerator c w t i := by
  refine Fin.addCases (m := 3) (n := 3) ?_ ?_ i
  · intro j
    simp only [numerator,scaleAt,Fin.addCases_left,coord_mul]
  · intro j
    simp only [numerator,scaleAt,Fin.addCases_right,total_mul]
    split <;> simp [mul_assoc]

private theorem den_scale (c : Fin 4) (r : ℝ) (w : Fin 4 → ℝ) (t : Fin 3 → ℝ) (i : Fin 6) :
    denominator c (r • w) t i = scaleAt c r i*denominator c w t i := by
  refine Fin.addCases (m := 3) (n := 3) ?_ ?_ i
  · intro j
    simp only [denominator,scaleAt,Fin.addCases_left,total_mul,coord_mul,mul_sub]
  · intro j
    simp only [denominator,scaleAt,Fin.addCases_right,total_mul,cap_mul]
    split <;> simp [mul_add,mul_sub,mul_assoc,sub_mul]

private theorem raw_scale (c : Fin 4) (r : ℝ) (w : Fin 4 → ℝ) (t : Fin 3 → ℝ) :
    rawValue c (r • w) t = (∏ i, scaleAt c r i^degrees i)*rawValue c w t := by
  have hm (p : Term 6) (hp : p ∈ marginTerms) : termValue c (r • w) t p =
      (∏ i, scaleAt c r i^degrees i)*termValue c w t p := by
    have h (i : Fin 6) :
        numerator c (r • w) t i^p.powers i * denominator c (r • w) t i^(degrees i-p.powers i) =
        scaleAt c r i^degrees i*(numerator c w t i^p.powers i*denominator c w t i^(degrees i-p.powers i)) := by
      rw [num_scale,den_scale,mul_pow,mul_pow]
      calc
        _ = (scaleAt c r i^p.powers i*scaleAt c r i^(degrees i-p.powers i))*
            (numerator c w t i^p.powers i*denominator c w t i^(degrees i-p.powers i)) := by ring
        _ = _ := by rw [← pow_add,add_comm (p.powers i),Nat.sub_add_cancel (fits p hp i)]
    simp only [termValue,h,Finset.prod_mul_distrib]
    ring
  unfold rawValue
  generalize marginTerms = l at hm ⊢
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons,List.sum_cons,mul_add,hm p List.mem_cons_self,
      ih (fun v hv => hm v (List.mem_cons_of_mem _ hv))]

private theorem raw_continuous (c : Fin 4) (t : Fin 3 → ℝ) : Continuous (fun w => rawValue c w t) := by
  have hcoord (i : Fin 3) : Continuous (fun w : Fin 4 → ℝ => coordinate c w i) := by
    unfold coordinate
    exact continuous_finsetSum _ (fun j _ => (continuous_apply j).mul continuous_const)
  have htot : Continuous total := by
    unfold total
    exact continuous_const.mul (continuous_finsetSum _ (fun j _ => continuous_apply j))
  have hp (i : Fin 3) : Continuous (fun w => capNumerator c w i) := by
    exact (hcoord _).add (hcoord _)
  have hN (i : Fin 6) : Continuous (fun w => numerator c w t i) := by
    refine Fin.addCases (m := 3) (n := 3) ?_ ?_ i
    · intro j
      simpa only [numerator,Fin.addCases_left] using hcoord j
    · intro j
      simp only [numerator,Fin.addCases_right]
      by_cases h : threshold j ≤ c
      · have hconst : Continuous (fun _ : Fin 4 → ℝ => t j) := continuous_const
        simp only [if_pos h]
        change Continuous (total * fun _ => t j)
        exact htot.mul hconst
      · simp only [if_neg h]
        exact continuous_const
  have hD (i : Fin 6) : Continuous (fun w => denominator c w t i) := by
    refine Fin.addCases (m := 3) (n := 3) ?_ ?_ i
    · intro j
      simp only [denominator,Fin.addCases_left]
      change Continuous (total - fun w => coordinate c w j)
      exact htot.sub (hcoord j)
    · intro j
      simp only [denominator,Fin.addCases_right]
      by_cases h : threshold j ≤ c
      · simp only [if_pos h]
        change Continuous ((fun w => capNumerator c w j) +
          (((fun w => capNumerator c w j) - total)*(fun _ => t j)))
        exact (hp j).add (((hp j).sub htot).mul continuous_const)
      · simp only [if_neg h]
        exact continuous_const
  unfold rawValue
  generalize marginTerms = l
  induction l with
  | nil => exact continuous_const
  | cons p l ih =>
    exact (continuous_const.mul (continuous_finsetProd _ fun i _ =>
      ((hN i).pow _).mul ((hD i).pow _))).add ih

private def point (w : Fin 4 → ℝ) (t : Fin 3 → ℝ) : Fin 6 → ℝ := Fin.append (w ∘ Fin.succ) t

private theorem point_left (w : Fin 4 → ℝ) (t : Fin 3 → ℝ) (i : Fin 3) :
    point w t (Fin.castAdd 3 i) = w i.succ := Fin.append_left _ _ i

private theorem point_right (w : Fin 4 → ℝ) (t : Fin 3 → ℝ) (i : Fin 3) :
    point w t (Fin.natAdd 3 i) = t i := Fin.append_right _ _ i

private theorem gauge_weights (w : Fin 4 → ℝ) (t : Fin 3 → ℝ) (h : w 0 = 1) :
    Paired96ChartMeaning.weights (point w t) = w := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [Paired96ChartMeaning.weights,h]
  · exact point_left w t j

private theorem gauge_cross (w : Fin 4 → ℝ) (t : Fin 3 → ℝ) : Paired96ChartMeaning.crossed (point w t) = t := by
  funext i
  exact point_right w t i

/-- The checked coefficient signs are needed only on the gauge with first weight one. -/
def GaugeMonotone (c : Fin 4) : Prop := ∀ (z z' : Fin 6 → ℝ), (∀ i, 0 ≤ z i) → (∀ i, z i ≤ z' i) →
  (LaurentSection.cleared (Paired96ChartData.chart c) Paired96ChartData.clearing marginTerms).value z ≤
  (LaurentSection.cleared (Paired96ChartData.chart c) Paired96ChartData.clearing marginTerms).value z'

set_option maxRecDepth 16000 in
private theorem monotone_open (c : Fin 4) (h : GaugeMonotone c) (w : Fin 4 → ℝ) (t : Fin 3 → ℝ)
    (hw : ∀ i, 0 ≤ w i) (h0 : 0 < w 0) (ht : ∀ i, 0 ≤ t i) : rawValue c w 0 ≤ rawValue c w t := by
  let r := w 0
  let v := r⁻¹ • w
  have hv (i : Fin 4) : 0 ≤ v i := mul_nonneg (inv_nonneg.mpr h0.le) (hw i)
  have hv0 : v 0 = 1 := inv_mul_cancel₀ h0.ne'
  have he : r • v = w := by
    dsimp [v]
    rw [smul_smul,mul_inv_cancel₀ h0.ne',one_smul]
  have hz (i : Fin 6) : 0 ≤ point v 0 i := by
    refine Fin.addCases (m := 3) (n := 3) ?_ ?_ i
    · intro j
      rw [point_left]
      exact hv j.succ
    · intro j
      rw [point_right]
      exact le_rfl
  have hle (i : Fin 6) : point v 0 i ≤ point v t i := by
    refine Fin.addCases (m := 3) (n := 3) ?_ ?_ i
    · intro j
      rw [point_left,point_left]
    · intro j
      rw [point_right,point_right]
      exact ht j
  have ha := h _ _ hz hle
  rw [← raw_gauge,← raw_gauge,gauge_weights _ _ hv0,gauge_weights _ _ hv0,gauge_cross,gauge_cross] at ha
  have hp : 0 ≤ ∏ i, scaleAt c r i^degrees i := by
    apply Finset.prod_nonneg
    intro i _
    apply pow_nonneg
    refine Fin.addCases (m := 3) (n := 3) ?_ ?_ i
    · intro j
      simpa only [scaleAt,Fin.addCases_left] using h0.le
    · intro j
      simp only [scaleAt,Fin.addCases_right]
      split <;> positivity
  rw [← he,raw_scale c r v 0,raw_scale c r v t]
  exact mul_le_mul_of_nonneg_left ha hp

set_option maxRecDepth 16000 in
private theorem monotone_closed (c : Fin 4) (h : GaugeMonotone c) (w : Fin 4 → ℝ) (t : Fin 3 → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ht : ∀ i, 0 ≤ t i) : rawValue c w 0 ≤ rawValue c w t := by
  let w' (r : ℝ) (i : Fin 4) := w i + if i = 0 then r else 0
  have hc : Continuous w' := continuous_pi fun i => by
    by_cases hi : i = 0
    · simp only [w',if_pos hi]
      fun_prop
    · simp only [w',if_neg hi,add_zero]
      exact continuous_const
  have ht0 : w' 0 = w := by funext i; simp [w']
  have hlim : Tendsto (fun r => rawValue c (w' r) t - rawValue c (w' r) 0)
      (𝓝[>] (0:ℝ)) (𝓝 (rawValue c w t-rawValue c w 0)) := by
    have he := ((raw_continuous c t).comp hc).sub ((raw_continuous c 0).comp hc)
    have hp := he.continuousAt (x := 0) |>.continuousWithinAt (s := Set.Ioi (0:ℝ))
    change Tendsto _ _ (𝓝 (rawValue c (w' 0) t - rawValue c (w' 0) 0)) at hp
    rwa [ht0] at hp
  apply sub_nonneg.mp
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 < r := hr
  apply sub_nonneg.mpr (monotone_open c h _ t ?_ ?_ ht)
  · intro i
    by_cases hi : i = 0
    · simpa only [w',if_pos hi] using add_nonneg (hw i) hr'.le
    · simpa only [w',if_neg hi,add_zero] using hw i
  · simpa only [w',if_true] using add_pos_of_nonneg_of_pos (hw 0) hr'

/-- Positive paired comparison throughout the ordered real CCF domain. -/
theorem positive_on_ordered_caps (h : ∀ c, GaugeMonotone c) (x : Fin 6 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (ho : x 2 ≤ x 1 ∧ x 1 ≤ x 0) (hc : SixRow96ChartGeometry.Capped x) : 0 < value x marginTerms := by
  obtain ⟨c,w,t,hw,hS,ht,hcoord⟩ := Paired96Simplex.cover x hx ho hc
  let x₀ : Fin 6 → ℝ := ![x 0,x 1,x 2,0,0,0]
  have hprod : 0 ≤ ∏ i, denominator c w t i^degrees i :=
    Finset.prod_nonneg fun i _ => pow_nonneg (hcoord i).1.le _
  have hzero (i : Fin 6) : 0 < denominator c w 0 i ∧ x₀ i*denominator c w 0 i = numerator c w 0 i := by
    refine Fin.addCases (m := 3) (n := 3) ?_ ?_ i
    · intro j
      have he : x₀ (Fin.castAdd 3 j) = x (Fin.castAdd 3 j) := by fin_cases j <;> rfl
      simpa only [numerator,denominator,Fin.addCases_left,he] using hcoord (Fin.castAdd 3 j)
    · intro j
      have he : x₀ (Fin.natAdd 3 j) = 0 := by fin_cases j <;> rfl
      simp only [numerator,denominator,Fin.addCases_right,he,Pi.zero_apply,mul_zero,zero_mul,add_zero]
      split
      · have hle := Paired96Simplex.total_le_cap c w j hw ‹_›
        exact ⟨(by norm_num [hS] : 0 < total w).trans_le hle,rfl⟩
      · exact ⟨zero_lt_one,rfl⟩
  have hm : 0 < value x₀ marginTerms := by
    change 0 < value ![x 0,x 1,x 2,0,0,0] marginTerms
    rw [Paired96Anchor.margin_at_zero]
    have := hx 0
    have := hx 1
    have := hx 2
    positivity
  have hs : 0 < rawValue c w 0 := by
    rw [raw_identity c w 0 x₀ (fun i => (hzero i).2)]
    exact mul_pos (Finset.prod_pos fun i _ => pow_pos (hzero i).1 _) hm
  have hb := hs.trans_le (monotone_closed c (h c) w t hw ht)
  rw [raw_identity c w t x (fun i => (hcoord i).2)] at hb
  exact pos_of_mul_pos_right hb hprod

end OMA.MDO4.Paired96Comparison
